/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.NatArith
import Mathlib.Tactic.Linarith

/-!
# Polynomially realized list operations

Basic operations on lists (emptiness, head, tail, cons) are finite-state scans or appends of the
encodings, and a left fold whose step lengthens the state by at most the length of the consumed
element plus a constant is polynomially realized (`PolyFun.foldl`). With a context carried along,
the step may also lengthen the state by the length of the context (`PolyFun.foldlCtx`); a fold
whose step is clamped to such a bound is polynomially realized with no growth hypothesis
(`PolyFun.foldlClamp`), and agrees with the unclamped fold when no step exceeds the bound
(`PolyFun.foldl_clampStep`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.NatArith

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

namespace PolyFun

theorem bitEncode_list_nil : bitEncode ([] : List γ) = [] := rfl

theorem bitEncode_list_cons (x : γ) (l : List γ) :
    bitEncode (x :: l) = delimit (bitEncode x) ++ bitEncode l := rfl

theorem length_bitEncode_list_cons (x : γ) (l : List γ) :
    (bitEncode (x :: l)).length = 2 * (bitEncode x).length + 1 + (bitEncode l).length := by
  rw [bitEncode_list_cons, List.length_append, BitstringEncoding.length_delimit]

theorem length_le_length_bitEncode (l : List γ) : l.length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons x l ih => rw [length_bitEncode_list_cons]; simp; omega

/- Emptiness of a raw bit string. -/
def nilStep : Bool → Bool → Bool × List Bool := fun _ _ => (true, [])

theorem scan_nil_true (t : List Bool) : scan nilStep (fun q => [!q]) true t = [false] := by
  induction t with
  | nil => rfl
  | cons b t ih => simpa [scan, nilStep] using ih

theorem exists_cons_delimit (p r : List Bool) : ∃ b t, delimit p ++ r = b :: t := by
  cases p with
  | nil => exact ⟨false, r, rfl⟩
  | cons x p => exact ⟨true, x :: (delimit p ++ r), rfl⟩

theorem isNil : PolyFun (fun l : List γ => l.isEmpty) := by
  refine ofScan nilStep (fun q => [!q]) false fun l => ?_
  cases l with
  | nil => rfl
  | cons x l =>
    rw [bitEncode_list_cons]
    obtain ⟨b, t, h⟩ := exists_cons_delimit (bitEncode x) (bitEncode l)
    rw [h]
    simp only [scan, nilStep, List.nil_append, scan_nil_true]
    rfl

theorem tail : PolyFun (fun l : List γ => l.tail) := by
  refine ⟨suffix, isPolyTime_suffix, fun l => ?_⟩
  cases l with
  | nil => rfl
  | cons x l => rw [bitEncode_list_cons, suffix_delimit_append]; rfl

theorem headD (d : γ) : PolyFun (fun l : List γ => l.headD d) := by
  have hp : PolyFun (fun l : List γ => (⟨payload (bitEncode l)⟩ : Raw)) :=
    ⟨payload, isPolyTime_payload, fun _ => rfl⟩
  obtain ⟨r, hr, hre⟩ := ite (isNil (γ := γ)) (const (⟨bitEncode d⟩ : Raw)) hp
  refine ⟨r, hr, fun l => ?_⟩
  rw [hre]
  cases l with
  | nil => rfl
  | cons x l => simp [bitEncode_list_cons, payload_delimit_append]

theorem cons : PolyFun (fun p : γ × List γ => p.1 :: p.2) :=
  ⟨fun x => x, isPolyTime_copy, fun _ => rfl⟩

/- Copies of a raw bit string. -/
theorem isPolyTime_copies (k : ℕ) : IsPolyTime (fun x : List Bool =>
    (List.replicate k x).flatten) := by
  induction k with
  | zero =>
    obtain ⟨r, hr, hre⟩ := const (α := Raw) (⟨[]⟩ : Raw)
    exact (show r = fun x => (List.replicate 0 x).flatten from funext fun x => hre ⟨x⟩) ▸ hr
  | succ k ih =>
    have := polyAppend ih isPolyTime_copy
    simpa [List.replicate_succ', List.flatten_append] using this

/-! ### Folds -/

/- One step of a fold: consume the head of the list. -/
def foldStep (step : β × γ → β) (p : β × List γ) : β × List γ :=
  match p.2 with
  | [] => p
  | x :: l => (step (p.1, x), l)

omit [BitstringEncoding β] [BitstringEncoding γ] in
theorem foldStep_iterate (step : β × γ → β) : ∀ (k : ℕ) (s : β) (l : List γ),
    (foldStep step)^[k] (s, l) = ((l.take k).foldl (fun s x => step (s, x)) s, l.drop k) := by
  intro k
  induction k with
  | zero => intro s l; simp
  | succ k ih =>
    intro s l
    cases l with
    | nil =>
      rw [Function.iterate_succ_apply]
      simp only [foldStep]
      rw [ih]; simp
    | cons x l =>
      rw [Function.iterate_succ_apply]
      simp only [foldStep]
      rw [ih]; simp

theorem polyFun_foldStep [Inhabited γ] {step : β × γ → β} (hstep : PolyFun step) :
    PolyFun (foldStep step) := by
  have h1 : PolyFun (fun p : β × List γ => (step (p.1, p.2.headD default), p.2.tail)) :=
    pair ((pair fst (snd.comp (headD default))).comp hstep) (snd.comp tail)
  refine (ite (snd.comp isNil) id' h1).congr fun p => ?_
  obtain ⟨s, l⟩ := p
  cases l <;> rfl

/- **Folds.** A left fold whose step lengthens the encoding of the state by at most the length of
the encoding of the consumed element plus a constant is polynomially realized. -/
theorem foldl [Inhabited γ] {step : β × γ → β} (hstep : PolyFun step) (c : ℕ)
    (hc : ∀ s x, (bitEncode (step (s, x))).length ≤ (bitEncode s).length + (bitEncode x).length
        + c) :
    PolyFun (fun p : β × List γ => p.2.foldl (fun s x => step (s, x)) p.1) := by
  let padF : β × List γ → Raw := fun p => ⟨(List.replicate (2 * c + 1) (bitEncode p)).flatten⟩
  have hpad : PolyFun padF := ⟨_, isPolyTime_copies (2 * c + 1), fun _ => rfl⟩
  -- the length of the state after `k` steps
  have hlen : ∀ (k : ℕ) (s : β) (l : List γ),
      (bitEncode ((foldStep step)^[k] (s, l))).length ≤
        (bitEncode (s, l)).length + 2 * c * min k l.length := by
    intro k
    induction k with
    | zero => intro s l; simp
    | succ k ih =>
      intro s l
      cases l with
      | nil =>
        rw [Function.iterate_succ_apply]
        simp only [foldStep]
        have := ih s []
        simp only [List.length_nil, Nat.min_zero, Nat.mul_zero, Nat.add_zero] at this ⊢
        exact this
      | cons x l =>
        rw [Function.iterate_succ_apply]
        simp only [foldStep]
        have h1 := ih (step (s, x)) l
        have h2 := hc s x
        simp only [length_bitEncode_pair, length_bitEncode_list_cons, List.length_cons] at h1 ⊢
        have : min (k + 1) (l.length + 1) = min k l.length + 1 := by omega
        rw [this]
        nlinarith
  have h := ofLoop (polyFun_foldStep hstep) id' hpad fst (fun p i _ => by
    obtain ⟨s, l⟩ := p
    refine (hlen i s l).trans ?_
    simp only [padF]
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hl : l.length ≤ (bitEncode (s, l)).length := by
      rw [length_bitEncode_pair]
      have := length_le_length_bitEncode l
      omega
    have : min i l.length ≤ (bitEncode (s, l)).length := (min_le_right _ _).trans hl
    nlinarith)
  refine h.congr fun p => ?_
  obtain ⟨s, l⟩ := p
  simp only
  rw [foldStep_iterate]
  have hk : l.length ≤ 3 * (bitEncode (padF (s, l), (s, l))).length + 1 := by
    rw [length_bitEncode_pair, length_bitEncode_pair]
    have := length_le_length_bitEncode l
    omega
  rw [List.take_of_length_le hk]

/-! ### A quadratic pad -/

/- One step of the squaring loop on `delimit x ++ acc`: append `x` to `acc`. -/
def sqStep (y : List Bool) : List Bool := delimit (payload y) ++ (suffix y ++ payload y)

theorem isPolyTime_sqStep : IsPolyTime sqStep :=
  polyAppend (isPolyTime_payload.comp polyDelimit) (polyAppend isPolyTime_suffix isPolyTime_payload)

theorem length_suffix_le (z : List Bool) : (suffix z).length ≤ z.length :=
  length_scan_le _ _ (fun q b => by
    cases q with
    | none => simp [sufStep]
    | some c => cases c <;> cases b <;> simp [sufStep]) (fun _ => rfl) _ _

theorem sqStep_bound (y : List Bool) : ∀ i,
    (payload (sqStep^[i] y)).length ≤ y.length ∧ (suffix (sqStep^[i] y)).length ≤ (i + 1)
        * y.length ∧
      (sqStep^[i] y).length ≤ (i + 4) * y.length + 1 := by
  intro i
  induction i with
  | zero => exact ⟨length_payload_le y, by simpa using length_suffix_le y, by simp; nlinarith⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize sqStep^[i] y = z at ih ⊢
    obtain ⟨h1, h2, -⟩ := ih
    unfold sqStep
    rw [payload_delimit_append, suffix_delimit_append]
    refine ⟨h1, ?_, ?_⟩
    · simp only [List.length_append]; nlinarith
    · simp only [List.length_append, BitstringEncoding.length_delimit]; nlinarith

theorem suffix_sqStep_iterate (x : List Bool) : ∀ k,
    suffix (sqStep^[k] (delimit x ++ [])) = (List.replicate k x).flatten := by
  intro k
  induction k with
  | zero => rw [Function.iterate_zero, id, suffix_delimit_append]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hp : ∀ k, payload (sqStep^[k] (delimit x ++ [])) = x := by
      intro k
      induction k with
      | zero => exact payload_delimit_append _ _
      | succ k ihk => rw [Function.iterate_succ_apply', sqStep, payload_delimit_append, ihk]
    rw [sqStep, suffix_delimit_append, ih, hp, List.replicate_succ', List.flatten_append]
    simp

/- **A quadratic pad.** A polynomial-time function on raw bit strings whose output on `x` has at
least `|x|²` bits. -/
def sqPad (x : List Bool) : List Bool :=
  suffix (sqStep^[(bitEncode (delimit x ++ [])).length + 1] (delimit x ++ []))

theorem isPolyTime_sqPad : IsPolyTime sqPad := by
  have hit := IsPolyTime.iterate_poly isPolyTime_sqStep
    (Polynomial.X * Polynomial.X + Polynomial.C 6 * Polynomial.X + Polynomial.C 3) (fun y i hi => by
      rw [length_bitEncode_list, length_bitEncode_list] at *
      have := (sqStep_bound y i).2.2
      have hm : i * y.length ≤ (3 * y.length + 1) * y.length := Nat.mul_le_mul_right _ hi
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      nlinarith)
  have hd : IsPolyTime (fun x : List Bool => delimit x ++ []) := by
    simpa using polyDelimit
  exact (hd.comp hit).comp isPolyTime_suffix

theorem length_sqPad (x : List Bool) : x.length * x.length ≤ (sqPad x).length := by
  unfold sqPad
  rw [suffix_sqStep_iterate, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul, length_bitEncode_list]
  simp only [List.length_append, BitstringEncoding.length_delimit, List.length_nil]
  nlinarith

/-! ### Folds with a context -/

/- **Folds with a context.** A left fold carrying a fixed context `t`, whose step lengthens the
encoding of the state by at most the lengths of the encodings of the consumed element and of the
context plus a constant, is polynomially realized. -/
theorem foldlCtx {δ : Type} [BitstringEncoding δ] [Inhabited γ] {step : (δ × β) × γ → β}
    (hstep : PolyFun step) (c : ℕ)
    (hc : ∀ t s x, (bitEncode (step ((t, s), x))).length ≤
      (bitEncode s).length + (bitEncode x).length + (bitEncode t).length + c) :
    PolyFun (fun p : δ × β × List γ => p.2.2.foldl (fun s x => step ((p.1, s), x)) p.2.1) := by
  -- the fold over `(t, s)` states keeps `t`
  let step' : (δ × β) × γ → δ × β := fun q => (q.1.1, step q)
  have hstep' : PolyFun step' := pair (fst.comp fst) hstep
  let padF : δ × β × List γ → Raw := fun p =>
    ⟨sqPad (bitEncode p) ++ sqPad (bitEncode p)
        ++ (List.replicate (2 * c + 3) (bitEncode p)).flatten⟩
  have hpad : PolyFun padF :=
    ⟨fun x => sqPad x ++ sqPad x ++ (List.replicate (2 * c + 3) x).flatten,
      polyAppend (polyAppend isPolyTime_sqPad isPolyTime_sqPad) (isPolyTime_copies _),
      fun _ => rfl⟩
  have hinit : PolyFun (fun p : δ × β × List γ => ((p.1, p.2.1), p.2.2)) :=
    pair (pair fst (snd.comp fst)) (snd.comp snd)
  have hout : PolyFun (fun q : (δ × β) × List γ => q.1.2) := fst.comp snd
  have hlen : ∀ (k : ℕ) (t : δ) (s : β) (l : List γ),
      (bitEncode ((foldStep step')^[k] ((t, s), l))).length ≤
        (bitEncode ((t, s), l)).length + 2 * ((bitEncode t).length + c) * min k l.length := by
    intro k
    induction k with
    | zero => intro t s l; simp
    | succ k ih =>
      intro t s l
      cases l with
      | nil =>
        rw [Function.iterate_succ_apply]
        simp only [foldStep]
        have := ih t s []
        simp only [List.length_nil, Nat.min_zero, Nat.mul_zero, Nat.add_zero] at this ⊢
        exact this
      | cons x l =>
        rw [Function.iterate_succ_apply]
        simp only [foldStep, step']
        have h1 := ih t (step ((t, s), x)) l
        have h2 := hc t s x
        simp only [length_bitEncode_pair, length_bitEncode_list_cons, List.length_cons] at h1 ⊢
        have : min (k + 1) (l.length + 1) = min k l.length + 1 := by omega
        rw [this]
        nlinarith
  have h := ofLoop (polyFun_foldStep hstep') hinit hpad hout (fun p i _ => by
    obtain ⟨t, s, l⟩ := p
    refine (hlen i t s l).trans ?_
    simp only [padF, List.length_append]
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have hsq := length_sqPad (bitEncode (t, s, l))
    have hl : l.length ≤ (bitEncode (t, s, l)).length := by
      rw [length_bitEncode_pair, length_bitEncode_pair]
      have := length_le_length_bitEncode l
      omega
    have ht : (bitEncode t).length ≤ (bitEncode (t, s, l)).length := by
      rw [length_bitEncode_pair]; omega
    have hts : (bitEncode ((t, s), l)).length ≤ 2 * (bitEncode (t, s, l)).length := by
      simp only [length_bitEncode_pair]; omega
    have : min i l.length ≤ (bitEncode (t, s, l)).length := (min_le_right _ _).trans hl
    have hm : ((bitEncode t).length + c) * min i l.length ≤
        ((bitEncode (t, s, l)).length + c) * (bitEncode (t, s, l)).length :=
      Nat.mul_le_mul (by omega) this
    nlinarith)
  refine h.congr fun p => ?_
  obtain ⟨t, s, l⟩ := p
  simp only
  have key : ∀ (k : ℕ) (s : β) (l : List γ), (foldStep step')^[k] ((t, s), l) =
      ((t, (l.take k).foldl (fun s x => step ((t, s), x)) s), l.drop k) := by
    intro k
    induction k with
    | zero => intro s l; simp
    | succ k ih =>
      intro s l
      cases l with
      | nil => rw [Function.iterate_succ_apply]; simp only [foldStep]; rw [ih]; simp
      | cons x l => rw [Function.iterate_succ_apply]; simp only [foldStep, step']; rw [ih]; simp
  rw [key]
  have hk : l.length ≤ 3 * (bitEncode (padF (t, s, l), ((t, s), l))).length + 1 := by
    simp only [length_bitEncode_pair]
    have := length_le_length_bitEncode l
    omega
  rw [List.take_of_length_le hk]

/-! ### Clamped folds -/

/- A fold step clamped to results at most the lengths of the old state, the element and the
context plus `c` longer; a longer result leaves the state unchanged. -/
def clampStep {δ : Type} [BitstringEncoding δ] (c : ℕ) (step : (δ × β) × γ → β)
    (q : (δ × β) × γ) : β :=
  if (bitEncode (step q)).length ≤
      (bitEncode q.1.2 ++ bitEncode q.2 ++ bitEncode q.1.1).length + c then step q else q.1.2

theorem polyFun_clampStep {δ : Type} [BitstringEncoding δ] (c : ℕ) {step : (δ × β) × γ → β}
    (hstep : PolyFun step) : PolyFun (clampStep c step) := by
  have hcat : PolyFun (fun q : (δ × β) × γ =>
      (⟨bitEncode q.1.2 ++ bitEncode q.2 ++ bitEncode q.1.1⟩ : Raw)) := by
    obtain ⟨r1, hr1, h1⟩ := (fst.comp snd : PolyFun (fun q : (δ × β) × γ => q.1.2))
    obtain ⟨r2, hr2, h2⟩ := (snd : PolyFun (fun q : (δ × β) × γ => q.2))
    obtain ⟨r3, hr3, h3⟩ := (fst.comp fst : PolyFun (fun q : (δ × β) × γ => q.1.1))
    exact ⟨fun x => r1 x ++ r2 x ++ r3 x, polyAppend (polyAppend hr1 hr2) hr3,
      fun q => by simp only [h1, h2, h3]; rfl⟩
  have hS : PolyFun (fun q : (δ × β) × γ => (⟨bitEncode (step q)⟩ : Raw)) := by
    obtain ⟨r, hr, hre⟩ := hstep
    exact ⟨r, hr, fun q => hre q⟩
  have hL : PolyFun (fun q : (δ × β) × γ => decide ((bitEncode (step q)).length ≤
      (bitEncode q.1.2 ++ bitEncode q.2 ++ bitEncode q.1.1).length + c)) := by
    refine (pair hS hcat).comp (of_raw (isPolyTime_lenLe c)
      (g := fun p : Raw × Raw => decide (p.1.bits.length ≤ p.2.bits.length + c)) fun p => ?_)
    change lenLe c (delimit p.1.bits ++ p.2.bits) = _
    rw [lenLe_delimit_append]
    rfl
  exact (ite hL hstep (fst.comp snd)).congr fun q => by simp [clampStep]

/- **Clamped folds.** A fold of a clamped step with a context is polynomially realized. -/
theorem foldlClamp {δ : Type} [BitstringEncoding δ] [Inhabited γ] (c : ℕ)
    {step : (δ × β) × γ → β} (hstep : PolyFun step) :
    PolyFun (fun p : δ × β × List γ =>
      p.2.2.foldl (fun s x => clampStep c step ((p.1, s), x)) p.2.1) :=
  foldlCtx (polyFun_clampStep c hstep) c fun t s x => by
    unfold clampStep
    dsimp only
    split
    · rename_i h; simp only [List.length_append] at h; omega
    · omega

/- A clamped fold computes the fold when no step of the fold is clamped. -/
theorem foldl_clampStep {δ : Type} [BitstringEncoding δ] (c : ℕ) (step : (δ × β) × γ → β)
    (t : δ) : ∀ (l : List γ) (s : β),
      (∀ (k : ℕ) (x : γ), x ∈ l → ∀ s', s' = (l.take k).foldl (fun s x => step ((t, s), x)) s →
        l.drop k = x :: (l.drop (k + 1)) →
        (bitEncode (step ((t, s'), x))).length ≤
          (bitEncode s').length + (bitEncode x).length + (bitEncode t).length + c) →
      l.foldl (fun s x => clampStep c step ((t, s), x)) s = l.foldl (fun s x => step ((t, s), x)) s
  | [], _, _ => rfl
  | x :: l, s, h => by
    simp only [List.foldl_cons]
    have hx : clampStep c step ((t, s), x) = step ((t, s), x) := by
      unfold clampStep
      rw [ite_eq_left]
      have := h 0 x (List.mem_cons_self) s (by simp) (by simp)
      simp only [List.length_append]
      omega
    rw [hx]
    refine foldl_clampStep c step t l _ fun k y hy s' hs' hd => ?_
    exact h (k + 1) y (List.mem_cons_of_mem _ hy) s' (by simpa using hs') (by simpa using hd)

end PolyFun

end Cslib.Complexity.PolynomialEncoding
