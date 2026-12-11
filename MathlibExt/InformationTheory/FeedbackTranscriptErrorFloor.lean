/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.SymmetricChannelCapacity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field



open scoped BigOperators ENNReal

namespace InformationTheory
namespace FeedbackTranscript

universe u v

private def Plan (X : Type u) (Y : Type v) : ℕ → Type (max u v)
  := Nat.rec PUnit (fun _ prev => PMF X × (X → Y → prev))

variable {X Y : Type*}

private theorem mass_sum {A : Type*} [Fintype A] (p : PMF A) :
    (∑ a, (p a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),
    ← tsum_fintype (L := .unconditional A), p.tsum_coe, ENNReal.toReal_one]

private theorem split_words [Fintype Y] {n : ℕ} (f : (Fin (n + 1) → Y) → ℝ) :
    (∑ y, f y) = ∑ a, ∑ t : Fin n → Y, f (Fin.cons a t) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Y)).sum_comp f,
    Fintype.sum_prod_type]; rfl

variable [Fintype X]

private noncomputable def wordMass (W : X → PMF Y) :
    (n : ℕ) → Plan X Y n → (Fin n → Y) → ℝ
  := Nat.rec (motive := fun n => Plan X Y n → (Fin n → Y) → ℝ) (fun _ _ => 1)
    (fun _ rec s y => ∑ x, (s.1 x).toReal *
      (((W x) (y 0)).toReal * rec (s.2 x (y 0)) (fun i => y i.succ)))

private theorem product_le_wordMass (W : X → PMF Y) (b : Y → ℝ)
    (hb : ∀ a, 0 ≤ b a) (hW : ∀ x a, b a ≤ ((W x) a).toReal) (n : ℕ) :
    ∀ (s : Plan X Y n) (y : Fin n → Y), (∏ i, b (y i)) ≤ wordMass W n s y := by
  classical
  induction n with
  | zero =>
    intro s y
    simp [wordMass]
  | succ n ih =>
    intro s y
    let t : Fin n → Y := fun i => y i.succ
    have ht : 0 ≤ ∏ i, b (t i) := Finset.prod_nonneg fun i _ => hb _
    have hstep (x : X) :
        b (y 0) * (∏ i, b (t i)) ≤
          ((W x) (y 0)).toReal * wordMass W n (s.2 x (y 0)) t :=
      mul_le_mul (hW x _) (ih (s.2 x (y 0)) t) ht ENNReal.toReal_nonneg
    calc
      (∏ i, b (y i)) = b (y 0) * ∏ i, b (t i) := Fin.prod_univ_succ _
      _ = ∑ x, (s.1 x).toReal * (b (y 0) * ∏ i, b (t i)) := by
        rw [← Finset.sum_mul, mass_sum, one_mul]
      _ ≤ wordMass W (n + 1) s y :=
        Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hstep x) ENNReal.toReal_nonneg

private theorem word_nonneg (W : X → PMF Y) (n : ℕ) (s : Plan X Y n) (y : Fin n → Y) :
    0 ≤ wordMass W n s y := by
  have h := product_le_wordMass W (fun _ => (0 : ℝ)) (fun _ => le_rfl)
    (fun _ _ => ENNReal.toReal_nonneg) n s y
  exact (Finset.prod_nonneg fun _ _ => (le_rfl : (0 : ℝ) ≤ 0)).trans h

variable [Fintype Y]

private theorem word_sum (W : X → PMF Y) (n : ℕ) :
    ∀ s : Plan X Y n, (∑ y, wordMass W n s y) = 1 := by
  classical
  induction n with
  | zero =>
    intro s
    simp [wordMass]
  | succ n ih =>
    intro s
    rw [split_words]
    have head_sum (a : Y) :
        (∑ t : Fin n → Y, wordMass W (n + 1) s (Fin.cons a t)) =
          ∑ x, (s.1 x).toReal * ((W x) a).toReal := by
      simp only [wordMass, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [← Finset.mul_sum]
      change _ * (_ * ∑ t,wordMass W n (s.2 x a) t) = _
      exact (congrArg (fun v => (s.1 x).toReal * (((W x) a).toReal*v)) (ih (s.2 x a))).trans
        (by rw [mul_one])
    simp_rw [head_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, mass_sum, mul_one]

private noncomputable def law (W : X → PMF Y) (n : ℕ) (s : Plan X Y n) : PMF (Fin n → Y) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (wordMass W n s y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => word_nonneg W n s y),
      word_sum W n s, ENNReal.ofReal_one])

private theorem law_real (W : X → PMF Y) (n : ℕ) (s : Plan X Y n) (y : Fin n → Y) :
    ((law W n s) y).toReal = wordMass W n s y := by
  change (ENNReal.ofReal (wordMass W n s y)).toReal = _
  exact ENNReal.toReal_ofReal (word_nonneg W n s y)

private noncomputable def avgError (W : X → PMF Y) {n k : ℕ}
    (enc : Fin (k + 1) → Plan X Y n)
    (dec : (Fin n → Y) → PMF (Fin (k + 1))) : ℝ :=
  (∑ m, ∑ y, ((law W n (enc m)) y).toReal * (1 - ((dec y) m).toReal)) /
    ((k : ℝ) + 1)

private theorem error_floor (W : X → PMF Y) (b : Y → ℝ)
    (hb : ∀ a, 0 ≤ b a) (hW : ∀ x a, b a ≤ ((W x) a).toReal)
    {n k : ℕ} (enc : Fin (k + 1) → Plan X Y n)
    (dec : (Fin n → Y) → PMF (Fin (k + 1))) :
    (k : ℝ) * (∑ a, b a) ^ n / ((k : ℝ) + 1) ≤ avgError W enc dec := by
  classical
  unfold avgError
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hprob (y : Fin n → Y) (m : Fin (k + 1)) : ((dec y) m).toReal ≤ 1 := by
    calc
      _ ≤ ∑ j, ((dec y) j).toReal :=
        Finset.single_le_sum (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ m)
      _ = 1 := mass_sum (dec y)
  have herrsum (y : Fin n → Y) :
      (∑ m : Fin (k + 1), (1 - ((dec y) m).toReal)) = (k : ℝ) := by
    rw [Finset.sum_sub_distrib, mass_sum]
    simp [nsmul_eq_mul]
  have hprod : (∑ a, b a) ^ n = ∑ y : Fin n → Y, ∏ i, b (y i) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) (a : Y) => b a))
  calc
    (k : ℝ) * (∑ a, b a) ^ n =
        ∑ y : Fin n → Y, (∏ i, b (y i)) * (k : ℝ) := by
      rw [hprod, ← Finset.sum_mul, mul_comm]
    _ = ∑ y : Fin n → Y, ∑ m : Fin (k + 1),
          (∏ i, b (y i)) * (1 - ((dec y) m).toReal) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, herrsum]
    _ ≤ ∑ y : Fin n → Y, ∑ m : Fin (k + 1),
          ((law W n (enc m)) y).toReal * (1 - ((dec y) m).toReal) := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun m _ => ?_
      rw [law_real]
      exact mul_le_mul_of_nonneg_right (product_le_wordMass W b hb hW n (enc m) y)
        (sub_nonneg.mpr (hprob y m))
    _ = _ := Finset.sum_comm

private theorem shared_error_floor {S : Type*} [Fintype S]
    (W : X → PMF Y) (b : Y → ℝ)
    (hb : ∀ a, 0 ≤ b a) (hW : ∀ x a, b a ≤ ((W x) a).toReal)
    (seed : PMF S) {n k : ℕ} (enc : S → Fin (k + 1) → Plan X Y n)
    (dec : S → (Fin n → Y) → PMF (Fin (k + 1))) :
    (k : ℝ) * (∑ a, b a) ^ n / ((k : ℝ) + 1) ≤
      ∑ s, (seed s).toReal * avgError W (enc s) (dec s) := by
  let L := (k : ℝ) * (∑ a, b a) ^ n / ((k : ℝ) + 1)
  calc
    L = ∑ s, (seed s).toReal * L := by rw [← Finset.sum_mul, mass_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (error_floor W b hb hW (enc s) (dec s))
        ENNReal.toReal_nonneg

end FeedbackTranscript

open FeedbackTranscript

private noncomputable def crossoverWithNoiseReport (z : PMF Bool) (e : ℝ≥0∞) (he : e ≤ 1)
    (x : Bool) : PMF (Option Bool × Bool) :=
  z.bind fun b =>
    (erasureChannel e he b).map (fun report => (report, Bool.xor x b))

private theorem erased_cell (z : PMF Bool) (e : ℝ≥0∞) (he : e ≤ 1) (x y : Bool) :
    ((crossoverWithNoiseReport z e he x) (none, y)).toReal =
      e.toReal * (z (Bool.xor x y)).toReal := by
  classical
  cases x <;> cases y <;>
    simp [crossoverWithNoiseReport, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      Fintype.sum_option, erasureChannel_none, Bool.xor,
      ENNReal.toReal_mul, mul_comm]

private theorem floor_raw {S : Type*} [Fintype S]
    (z : PMF Bool) (e : ℝ≥0∞) (he : e ≤ 1) (seed : PMF S)
    {n k : ℕ} (enc : S → Fin (k + 1) → Plan Bool (Option Bool × Bool) n)
    (dec : S → (Fin n → Option Bool × Bool) → PMF (Fin (k + 1))) :
    let α := 2 * e.toReal * min (z true).toReal (z false).toReal
    let err := ∑ s, (seed s).toReal *
      avgError (crossoverWithNoiseReport z e he) (enc s) (dec s)
    (k : ℝ) * α ^ n / ((k : ℝ) + 1) ≤ err ∧
      (0 < k → 0 < e.toReal → 0 < (z true).toReal → 0 < (z false).toReal →
        0 < err) := by
  classical
  let a := e.toReal * min (z true).toReal (z false).toReal
  let b : Option Bool × Bool → ℝ := fun o =>
    match o.1 with
    | none => a
    | some _ => 0
  have ha : 0 ≤ a := mul_nonneg ENNReal.toReal_nonneg
    (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hb (o : Option Bool × Bool) : 0 ≤ b o := by
    obtain ⟨s, y⟩ := o
    cases s <;> simp [b, ha]
  have hW (x : Bool) (o : Option Bool × Bool) :
      b o ≤ ((crossoverWithNoiseReport z e he x) o).toReal := by
    obtain ⟨s, y⟩ := o
    cases s with
    | some v => exact ENNReal.toReal_nonneg
    | none =>
      rw [erased_cell]
      change e.toReal * min (z true).toReal (z false).toReal ≤ _
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      cases Bool.xor x y
      · exact min_le_right _ _
      · exact min_le_left _ _
  have hmass : (∑ o, b o) = 2 * e.toReal * min (z true).toReal (z false).toReal := by
    simp [b, a, Fintype.sum_prod_type, Fintype.sum_option]; ring
  have h := shared_error_floor (crossoverWithNoiseReport z e he) b hb hW seed enc dec
  rw [hmass] at h
  refine ⟨h, ?_⟩
  intro hk hε h₁ h₀
  have ha' : 0 < 2 * e.toReal * min (z true).toReal (z false).toReal :=
    mul_pos (mul_pos (by norm_num) hε) (lt_min h₁ h₀)
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  exact (div_pos (mul_pos hk' (pow_pos ha' n)) (by positivity)).trans_le h

/-- **Even causal feedback cannot remove the ambiguity of an erased crossover report.**
A bit is flipped by independent noise of probabilities $p_0,p_1$. The receiver gets the
flipped bit and the noise report, which is erased with probability $e$. For $k+1$ uniform
messages, every fixed-length randomized code has average error at least
$k(2e\min(p_0,p_1))^n/(k+1)$. At each step the encoder may condition its next decision on
its own input and the output just received. A finite shared random seed is allowed. For
positive $k,e,p_0,p_1$ the error is strictly positive, regardless of block length.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.35(b,c), p. 471, asks for the zero-error capacities
without and with feedback. The finite-length lower bound for randomized causal strategies
is proved here; no variable-length termination convention is assumed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem feedback_transcript_error_floor {S : Type*} [Fintype S]
    (z : PMF Bool) (e : ℝ≥0∞) (he : e ≤ 1) (seed : PMF S) (n k : ℕ) :
    let Y := Option Bool × Bool
    let plans : ℕ → Type := Nat.rec (PUnit : Type) (fun _ prev => PMF Bool × (Bool → Y → prev))
    let W := fun x : Bool => z.bind fun b =>
      (erasureChannel e he b).map (fun report => (report,Bool.xor x b))
    let mass := Nat.rec (motive := fun m => plans m → (Fin m → Y) → ℝ) (fun _ _ => 1)
      (fun _ rec s y => ∑ x, (s.1 x).toReal *
        (((W x) (y 0)).toReal * rec (s.2 x (y 0)) (fun i => y i.succ)))
    ∀ (enc : S → Fin (k+1) → plans n) (dec : S → (Fin n → Y) → PMF (Fin (k+1))),
      let α := 2 * e.toReal * min (z true).toReal (z false).toReal
      let err := ∑ s, (seed s).toReal *
        ((∑ m, ∑ y, mass n (enc s m) y * (1-((dec s y) m).toReal))/((k:ℝ)+1))
      (k:ℝ)*α^n/((k:ℝ)+1) ≤ err ∧
        (0 < k → 0 < e.toReal → 0 < (z true).toReal → 0 < (z false).toReal → 0 < err) := by
  intro Y plans W mass enc dec α err
  have eq : err = ∑ s, (seed s).toReal *
      avgError (crossoverWithNoiseReport z e he) (enc s) (dec s) := by
    dsimp only [err,avgError]
    apply Finset.sum_congr rfl;intro s _;congr 1
    apply congrArg (fun v : ℝ => v/((k:ℝ)+1))
    apply Finset.sum_congr rfl;intro m _;apply Finset.sum_congr rfl;intro y _
    exact congrArg (fun v => v*(1-((dec s y) m).toReal))
      (law_real (crossoverWithNoiseReport z e he) n (enc s m) y).symm
  rw [eq];exact floor_raw z e he seed enc dec

end InformationTheory
