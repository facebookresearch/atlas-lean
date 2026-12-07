/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.BigOperators.Fin

/-!
# XOR construction of two distributions

For two laws on the same finite type, choose a Boolean selector of a prescribed XOR parity
uniformly, then draw the coordinates independently from the selected laws. At arity `n + 1`,
the first `n` selector bits are free and the final bit enforces the parity. Uniform seed
encodings of the input laws give a uniform seed encoding of the output law.
-/

public section

open scoped BigOperators ENNReal

namespace MathlibExt.Probability.XorConstruction

/-- The XOR of the bits of a Boolean tuple, with the empty tuple having parity `false`. -/
@[expose] def parity : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, b => xor (parity (Fin.init b)) (b (Fin.last n))

/-- Boolean selectors of length `k` having XOR parity `c`. -/
abbrev ParitySelector (k : ℕ) (c : Bool) := {b : Fin k → Bool // parity b = c}

/-- Complete `n` free bits to a selector of length `n + 1` by appending their XOR with `c`.
The inverse drops the last bit. -/
@[expose] def selectorEquiv (n : ℕ) (c : Bool) : (Fin n → Bool) ≃ ParitySelector (n + 1) c where
  toFun b := ⟨Fin.snoc b (xor (parity b) c), by
    simp only [parity, Fin.init_snoc, Fin.snoc_last, ← Bool.xor_assoc, Bool.xor_self,
      Bool.false_xor]⟩
  invFun b := Fin.init b.val
  left_inv b := by simp only [Fin.init_snoc]
  right_inv := by
    rintro ⟨b, hb⟩
    apply Subtype.ext
    change Fin.snoc (Fin.init b) (xor (parity (Fin.init b)) c) = b
    change xor (parity (Fin.init b)) (b (Fin.last n)) = c at hb
    rw [← hb, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, Fin.snoc_init_self]

instance (n : ℕ) (c : Bool) : Nonempty (ParitySelector (n + 1) c) :=
  ⟨selectorEquiv n c (fun _ ↦ false)⟩

/-- Each parity class at arity `n + 1` contains exactly `2 ^ n` selectors. -/
theorem card_paritySelector (n : ℕ) (c : Bool) :
    Fintype.card (ParitySelector (n + 1) c) = 2 ^ n := by
  rw [← Fintype.card_congr (selectorEquiv n c)]
  simp

/-- Completing uniformly drawn free bits yields the uniform law on the chosen parity class. -/
theorem map_uniform_selectorEquiv (n : ℕ) (c : Bool) :
    (PMF.uniformFintype (Fin n → Bool)).map (selectorEquiv n c) =
      PMF.uniformFintype (ParitySelector (n + 1) c) := by
  classical
  let e := selectorEquiv n c
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, ← Fintype.card_congr e]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [e]
  · intro a _ ha
    exact ite_eq_right (fun h ↦ ha (e.injective (h.symm.trans (e.apply_symm_apply b).symm)))
  · simp

variable {ι α S T U : Type*}

private noncomputable def piLaw [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) : PMF (ι → α) :=
  PMF.ofFintype (fun x ↦ ∏ i, p i (x i)) (by
    have hs (i : ι) : ∑ a, p i a = 1 := by
      simpa only [tsum_fintype] using (p i).tsum_coe
    rw [← Fintype.prod_sum]
    simp only [hs, Finset.prod_const_one])

private theorem map_piLaw [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype S] (p : ι → PMF S)
    (f : ι → S → α) :
    (piLaw p).map (fun r i ↦ f i (r i)) = piLaw (fun i ↦ (p i).map (f i)) := by
  classical
  ext x
  simp only [PMF.map_apply, tsum_fintype, piLaw, PMF.ofFintype_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : x = fun i ↦ f i (r i)
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ f i (r i) := by
      simpa only [funext_iff, not_forall] using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

private theorem uniform_piLaw [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S] :
    piLaw (fun _ : ι ↦ PMF.uniformFintype S) = PMF.uniformFintype (ι → S) := by
  classical
  ext r
  simp only [piLaw, PMF.ofFintype_apply, PMF.uniformFintype_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

private theorem bind_uniform_eq_map [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (f : S → T → U) :
    (PMF.uniformFintype S).bind (fun s ↦ (PMF.uniformFintype T).map (f s)) =
      (PMF.uniformFintype (S × T)).map (fun st ↦ f st.1 st.2) := by
  classical
  have hInv : ((Fintype.card S : ℝ≥0∞) * Fintype.card T)⁻¹ =
      (Fintype.card S : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ :=
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))
  ext z
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul, hInv, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  split <;> simp_all

variable [Fintype α]

/-- **XOR construction of two distributions on a finite type.** At arity `n + 1`, choose
uniformly among the Boolean tuples of XOR parity `c`. Independently draw each coordinate
from `p₀` for a false selector bit and from `p₁` for a true selector bit.

Source: A. Sahai and S. Vadhan, [*A Complete Problem for Statistical Zero Knowledge*][sv],
J. ACM 50(2), 2003, Lemma 3.5, p. 210 (the definitions of the two output distributions).

[sv]: https://web.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf -/
noncomputable def xorLaw (p₀ p₁ : PMF α) (n : ℕ) (c : Bool) : PMF (Fin (n + 1) → α) :=
  (PMF.uniformFintype (ParitySelector (n + 1) c)).bind
    (fun b ↦ piLaw (fun i ↦ cond (b.val i) p₁ p₀))

/-- For laws on a finite type, the mass of `x` is the uniform average of the independent
product masses over all selectors of parity `c`. -/
theorem xorLaw_apply (p₀ p₁ : PMF α) (n : ℕ) (c : Bool) (x : Fin (n + 1) → α) :
    xorLaw p₀ p₁ n c x =
      ∑ b : ParitySelector (n + 1) c,
        ((2 : ℝ≥0∞) ^ n)⁻¹ * ∏ i, cond (b.val i) p₁ p₀ (x i) := by
  simp only [xorLaw, PMF.bind_apply, tsum_fintype, PMF.uniformFintype_apply,
    card_paritySelector, Nat.cast_pow, Nat.cast_ofNat, piLaw, PMF.ofFintype_apply]

/-- Complete the free selector bits and apply the selected input map to a separate seed at each
coordinate. The two input maps use a common seed type `S`. -/
@[expose] def xorSeed {n : ℕ} (f₀ f₁ : S → α) (c : Bool)
    (r : (Fin n → Bool) × (Fin (n + 1) → S)) : Fin (n + 1) → α :=
  fun i ↦ cond ((selectorEquiv n c r.1).val i) f₁ f₀ (r.2 i)

/-- For laws on a finite type obtained from uniform seeds of the same nonempty finite type,
`xorSeed` sends uniform free bits and independently uniform coordinate seeds to `xorLaw`.
For a seed type that is a Boolean cube, all the seeds together form a uniform bit string. -/
theorem map_uniform_xorSeed [Fintype S] [Nonempty S] (p₀ p₁ : PMF α) (f₀ f₁ : S → α)
    (h₀ : (PMF.uniformFintype S).map f₀ = p₀) (h₁ : (PMF.uniformFintype S).map f₁ = p₁)
    (n : ℕ) (c : Bool) :
    (PMF.uniformFintype ((Fin n → Bool) × (Fin (n + 1) → S))).map (xorSeed f₀ f₁ c) =
      xorLaw p₀ p₁ n c := by
  rw [← bind_uniform_eq_map (fun b r ↦ xorSeed f₀ f₁ c (b, r)), xorLaw,
    ← map_uniform_selectorEquiv, PMF.bind_map]
  congr 1
  funext b
  change (PMF.uniformFintype (Fin (n + 1) → S)).map
      (fun r i ↦ cond ((selectorEquiv n c b).val i) f₁ f₀ (r i)) = _
  rw [← uniform_piLaw (ι := Fin (n + 1)) (S := S), map_piLaw]
  congr 1
  funext i
  cases (selectorEquiv n c b).val i <;> assumption

/-- For laws on a finite type obtained from uniform seeds of possibly different nonempty
finite types, use the product seed type, with each input map reading its own component.
Uniform pairs have uniform projections, so this preserves both input laws. -/
theorem map_uniform_xorSeed_prod [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (p₀ p₁ : PMF α) (f₀ : S → α) (f₁ : T → α)
    (h₀ : (PMF.uniformFintype S).map f₀ = p₀) (h₁ : (PMF.uniformFintype T).map f₁ = p₁)
    (n : ℕ) (c : Bool) :
    (PMF.uniformFintype ((Fin n → Bool) × (Fin (n + 1) → S × T))).map
        (xorSeed (f₀ ∘ Prod.fst) (f₁ ∘ Prod.snd) c) = xorLaw p₀ p₁ n c := by
  have hs : (PMF.uniformFintype (S × T)).map Prod.fst = PMF.uniformFintype S := by
    change (PMF.uniformFintype (S × T)).map (fun st ↦ Function.const T st.1 st.2) = _
    simpa only [PMF.map_const, PMF.bind_pure] using
      (bind_uniform_eq_map (fun (s : S) ↦ Function.const T s)).symm
  have ht : (PMF.uniformFintype (S × T)).map Prod.snd = PMF.uniformFintype T := by
    change (PMF.uniformFintype (S × T)).map (fun st ↦ id st.2) = _
    simpa only [PMF.map_id, PMF.bind_const] using
      (bind_uniform_eq_map (fun (_ : S) ↦ (id : T → T))).symm
  apply map_uniform_xorSeed
  · rwa [← PMF.map_comp, hs]
  · rwa [← PMF.map_comp, ht]

end MathlibExt.Probability.XorConstruction
