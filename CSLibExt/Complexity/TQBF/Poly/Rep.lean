/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Poly.Iterate
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
public import CSLibExt.Computability.Complexity.MapFirst
public import Mathlib.Tactic.FunProp

/-!
# Polynomial-time functions through raw encodings

`PolyRep h` says that `h : α → β` is computed, on canonical encodings, by a polynomial-time map
of raw bit strings: there is `F : List Bool → List Bool` with `IsPolyTime F` and
`F (bitEncode a) = bitEncode (h a)`. Unlike `IsPolyTime`, this is closed under pairing for every
domain (`polyRep_pair`), so functions can be assembled from parts; it implies `IsPolyTime`
(`PolyRep.isPolyTime`). The closure lemmas are registered for `fun_prop`.

`PolyRep.loop` iterates a `PolyRep` step a number of times that is polynomial in the input, when
the intermediate values stay polynomially long: the raw map runs the iteration on a pair of a
padding word and the raw value, truncating the value to the padding length, so that every run of
the iterated machine, also on raw strings that encode nothing, stays polynomially long.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Poly

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding (isPolyTime_unframeBits)

/-- Raw bit strings. -/
abbrev Bits := List Bool

theorem isPolyTime_of_eq' {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  rwa [show g = f from (funext h).symm]

/-- **Polynomial-time computation through raw encodings.** A map $h : \alpha \to \beta$ between
types with canonical bitstring encodings $e$ is computed through raw encodings when there is a
polynomial-time map $F$ on bit strings with $F(e(a)) = e(h(a))$ for every $a \in \alpha$. -/
@[fun_prop]
def PolyRep {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (h : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ a, F (bitEncode a) = bitEncode (h a)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

theorem PolyRep.isPolyTime {h : α → β} (hh : PolyRep h) : IsPolyTime h := by
  obtain ⟨F, hF, eF⟩ := hh
  exact polyEncoded hF eF

theorem isPolyTime_id' : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode

@[fun_prop]
theorem polyRep_id : PolyRep (fun a : α => a) := ⟨fun s => s, isPolyTime_id', fun _ => rfl⟩

@[fun_prop]
theorem polyRep_const (c : β) : PolyRep (fun _ : α => c) :=
  ⟨fun _ => bitEncode c, polyConst _, fun _ => rfl⟩

@[fun_prop]
theorem polyRep_comp {f : β → γ} {g : α → β} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => f (g a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨F ∘ G, hG.comp hF, fun a => by simp [eG, eF]⟩

@[fun_prop]
theorem polyRep_pair {f : α → β} {g : α → γ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => (f a, g a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨fun s => delimit (F s) ++ G s, polyAppend (hF.comp polyDelimit) hG, fun a => ?_⟩
  change delimit (F (bitEncode a)) ++ G (bitEncode a) = delimit (bitEncode (f a)) ++ _
  rw [eF, eG]

theorem polyRep_prodFst : PolyRep (Prod.fst : β × γ → β) :=
  ⟨field true false, polyField true false, fun p => by
    rcases p with ⟨a, b⟩
    change field true false (delimit (bitEncode a) ++ bitEncode b) = _
    simp [field_delimit]⟩

theorem polyRep_prodSnd : PolyRep (Prod.snd : β × γ → γ) :=
  ⟨field false true, polyField false true, fun p => by
    rcases p with ⟨a, b⟩
    change field false true (delimit (bitEncode a) ++ bitEncode b) = _
    simp [field_delimit]⟩

@[fun_prop]
theorem polyRep_fst {f : α → β × γ} (hf : PolyRep f) : PolyRep (fun a => (f a).1) :=
  polyRep_comp polyRep_prodFst hf

@[fun_prop]
theorem polyRep_snd {f : α → β × γ} (hf : PolyRep f) : PolyRep (fun a => (f a).2) :=
  polyRep_comp polyRep_prodSnd hf

/-- A polynomial-time map out of raw bit strings is computed through raw encodings. -/
theorem polyRep_of_isPolyTime_bits {g : Bits → β} (hg : IsPolyTime g) : PolyRep g :=
  ⟨fun s => bitEncode (g (unframeBits s)), (isPolyTime_unframeBits.comp hg).comp polyEncode,
    fun s => by
      change bitEncode (g (unframeBits (bitEncode s))) = _
      rw [unframeBits_encode]⟩

theorem polyRep_of_eq {f g : α → β} (hf : PolyRep f) (h : ∀ a, f a = g a) : PolyRep g := by
  rwa [show g = f from (funext h).symm]

/-! ### Length bounds -/

theorem eval_mono' (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b :=
  MetaMathlibExt.TM2Composition.eval_mono p h

/-- A polynomial-time map has polynomially long outputs. -/
theorem PolyRep.length_le {h : α → β} (hh : PolyRep h) :
    ∃ q : Polynomial ℕ, ∀ a, (bitEncode (h a)).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨m⟩ := hh.isPolyTime
  exact ⟨MetaMathlibExt.TM2Composition.midPoly m,
    fun a => Cslib.Complexity.Preimage.output_length_le m a⟩

/-! ### Iteration -/

/-- **Stabilisation of an iteration.** If a measure $\mu$ decreases strictly under $f$ while it is
nonzero, and $f$ fixes the points of measure zero, then $f^{n}(b) = f^{\mu(b)}(b)$ for every
$n \ge \mu(b)$. -/
theorem iterate_stable {β : Type} {f : β → β} (μ : β → ℕ) (hfix : ∀ b, μ b = 0 → f b = b)
    (hdec : ∀ b, μ b ≠ 0 → μ (f b) < μ b) (b : β) {n : ℕ} (hn : μ b ≤ n) :
    f^[n] b = f^[μ b] b := by
  have hle : ∀ j, μ (f^[j] b) ≤ μ b - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      by_cases h0 : μ (f^[j] b) = 0
      · rw [hfix _ h0, h0]
        exact Nat.zero_le _
      · have := hdec _ h0
        omega
  have h0 : μ (f^[μ b] b) = 0 := by have := hle (μ b); omega
  obtain ⟨t, rfl⟩ : ∃ t, n = μ b + t := ⟨n - μ b, by omega⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega), hfix _ h0]

/-- The clamped step on (padding, raw value): apply `F` and truncate to the padding length. -/
def clampStep (F : Bits → Bits) (p : Bits × Bits) : Bits × Bits :=
  (p.1, (F p.2).take p.1.length)

theorem isPolyTime_clampStep {F : Bits → Bits} (hF : IsPolyTime F) :
    IsPolyTime (clampStep F) := by
  let fa : Bits → Bits := fun r => unframeBits (field true false r)
  let fb : Bits → Bits := fun r => unframeBits (field false true r)
  have ha : IsPolyTime fa := (polyField true false).comp isPolyTime_unframeBits
  have hb : IsPolyTime fb := (polyField false true).comp isPolyTime_unframeBits
  let z : Bits → Bits := fun s => s.map fun _ => false
  have hz : IsPolyTime z := by
    let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [false])
    have e : Cslib.Complexity.PolynomialEncoding.StreamScan.scan step (fun _ => []) () = z := by
      funext s
      induction s with
      | nil => rfl
      | cons b s ih =>
        change [false] ++ _ = false :: s.map _
        rw [ih]
        rfl
    exact e ▸ polyScan step (fun _ => []) ()
  have hn : IsPolyTime (fun r => List.replicate (fa r).length false) :=
    isPolyTime_of_eq' (ha.comp hz)
      (fun r => by simp [z, List.map_const'])
  have hG : IsPolyTime (fun r => (fa r, (F (fb r)).take (fa r).length)) :=
    Cslib.Complexity.PolynomialEncoding.isPolyTime_pair ha
      (Cslib.Complexity.PolynomialEncoding.isPolyTime_take_replicate (hb.comp hF) hn)
  refine polyFromRaw hG (fun p => ?_)
  rcases p with ⟨a, b⟩
  change (unframeBits (field true false (delimit (bitEncode a) ++ bitEncode b)),
    (F (unframeBits (field false true (delimit (bitEncode a) ++ bitEncode b)))).take
      (unframeBits (field true false (delimit (bitEncode a) ++ bitEncode b))).length) = _
  simp [field_delimit, unframeBits_encode, clampStep]

theorem length_encode_bits' (x : Bits) : (bitEncode x).length = 3 * x.length :=
  Cslib.Complexity.PolynomialEncoding.length_encode_bits x

theorem length_encode_prod (a : β) (b : γ) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

theorem clampStep_iterate (F : Bits → Bits) (p s : Bits) (i : ℕ) :
    ((clampStep F)^[i] (p, s)).1 = p ∧
      ((clampStep F)^[i] (p, s)).2.length ≤ s.length + p.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    simp only [clampStep, List.length_take, ih.1]
    omega

/-- **Iteration through raw encodings.** Let `step` be computed through raw encodings, and let
$\mu$ be a measure that decreases strictly under `step` while nonzero, with `step` fixing the
points of measure zero. If, for some polynomial $q$, $\mu(b) \le q(|e(b)|)$ and every
$\mathrm{step}^i(b)$ with $i \le \mu(b)$ has an encoding of length at most $q(|e(b)|)$, then
$b \mapsto \mathrm{step}^{\mu(b)}(b)$ is computed through raw encodings. -/
theorem PolyRep.loop {step : β → β} (hs : PolyRep step) (μ : β → ℕ) (q : Polynomial ℕ)
    (hfix : ∀ b, μ b = 0 → step b = b) (hdec : ∀ b, μ b ≠ 0 → μ (step b) < μ b)
    (hμ : ∀ b, μ b ≤ q.eval (bitEncode b).length)
    (hlen : ∀ b, ∀ i ≤ μ b, (bitEncode (step^[i] b)).length ≤ q.eval (bitEncode b).length) :
    PolyRep (fun b => step^[μ b] b) := by
  obtain ⟨F, hF, eF⟩ := hs
  let pad : Bits → Bits := fun s => List.replicate (q.eval s.length) false
  have hpad : IsPolyTime pad := polySize q
  let R : Bits → Bits := fun s =>
    ((clampStep F)^[(bitEncode (pad s, s)).length + 1] (pad s, s)).2
  have hit := isPolyTime_iterate_of_bound (isPolyTime_clampStep hF)
    (2 * Polynomial.X) (fun ps i _ => by
      rcases ps with ⟨p, s⟩
      obtain ⟨h1, h2⟩ := clampStep_iterate F p s i
      rw [show (clampStep F)^[i] (p, s) = (p, ((clampStep F)^[i] (p, s)).2) from
        Prod.ext h1 rfl]
      simp only [length_encode_prod, length_encode_bits', Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      omega)
  have hR : IsPolyTime R :=
    ((Cslib.Complexity.PolynomialEncoding.isPolyTime_pair hpad isPolyTime_id').comp hit).comp
      (Cslib.Complexity.PolynomialEncoding.isPolyTime_prod_snd)
  refine ⟨R, hR, fun b => ?_⟩
  have hstab : ∀ n, μ b ≤ n → step^[n] b = step^[μ b] b :=
    fun n hn => iterate_stable μ hfix hdec b hn
  have hall : ∀ j, (bitEncode (step^[j] b)).length ≤ q.eval (bitEncode b).length := by
    intro j
    by_cases hj : j ≤ μ b
    · exact hlen b j hj
    · rw [hstab j (by omega)]
      exact hlen b (μ b) le_rfl
  have key : ∀ j, (clampStep F)^[j] (pad (bitEncode b), bitEncode b) =
      (pad (bitEncode b), bitEncode (step^[j] b)) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [clampStep, Prod.mk.injEq, true_and]
      have e : F (bitEncode (step^[j] b)) = bitEncode (step^[j + 1] b) := by
        rw [eF, Function.iterate_succ_apply']
      rw [e]
      apply List.take_of_length_le
      simp only [pad, List.length_replicate]
      exact hall (j + 1)
  change ((clampStep F)^[_] (pad (bitEncode b), bitEncode b)).2 = _
  rw [key]
  dsimp only
  rw [hstab]
  rw [length_encode_prod, length_encode_bits', length_encode_bits']
  have := hμ b
  simp only [pad, List.length_replicate]
  omega

end Cslib.Complexity.TQBF.Poly
