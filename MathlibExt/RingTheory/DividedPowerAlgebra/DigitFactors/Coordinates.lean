/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Presentation
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

/-!
# Coefficient readers for the divided-power basis
-/

@[expose] public noncomputable section
open MvPolynomial Finsupp
namespace DividedPowerDigits
variable (p : ℕ) [Fact p.Prime]

def index (i n : ℕ) : ℕ →₀ ℕ :=
  if _h : n / p < n then single i (n % p) + index (i+1) (n/p) else 0
termination_by n

def unitCoeff (n : ℕ) : F p :=
  if _h : n / p < n then ((n % p).factorial : F p)⁻¹ * unitCoeff (n/p) else 1
termination_by n

private lemma less (n : ℕ) (h : n ≠ 0) : n / p < n :=
  Nat.div_lt_self (Nat.pos_of_ne_zero h) (Fact.out : p.Prime).one_lt

lemma unit_ne (n : ℕ) : unitCoeff p n ≠ 0 := by
  rw [unitCoeff]; split
  · exact mul_ne_zero (inv_ne_zero (fac_ne p (Nat.mod_lt _ (Fact.out : p.Prime).pos)))
      (unit_ne (n/p))
  · exact one_ne_zero
termination_by n

omit [Fact p.Prime] in
private lemma before (k i n : ℕ) (hi : i < k) : index p k n i = 0 := by
  rw [index]; split
  · simp [single_eq_of_ne (by omega : i ≠ k), before (k+1) i (n/p) (by omega)]
  · rfl
termination_by n

lemma bounded (k n i : ℕ) : index p k n i < p := by
  rw [index]; split
  · by_cases e : i = k
    · subst i; simp [before p (k+1) k (n/p) (by omega), Nat.mod_lt _ (Fact.out : p.Prime).pos]
    · simpa [single_eq_of_ne e] using bounded (k+1) (n/p) i
  · exact (Fact.out : p.Prime).pos
termination_by n

lemma weight_index (k n : ℕ) : Finsupp.weight (fun i : ℕ => p ^ i) (index p k n) = p ^ k * n := by
  by_cases hn : n = 0
  · subst n; simp [index]
  rw [index, dite_eq_left (less p n hn), map_add, Finsupp.weight_single,
    weight_index (k + 1) (n / p), nsmul_eq_mul]
  change (n % p) * p ^ k + p ^ (k + 1) * (n / p) = p ^ k * n
  rw [Nat.mul_comm (n % p), pow_succ, mul_assoc, ← Nat.mul_add, Nat.mod_add_div]
termination_by n
decreasing_by exact less p n hn

lemma index_injective : Function.Injective (index p 0) := fun a b h => by
  simpa [weight_index] using congrArg (Finsupp.weight (R := ℕ) (fun i : ℕ => p ^ i)) h

private lemma polynomial_word (k n : ℕ) : word p (X : ℕ → P p) k n =
    monomial (index p k n) (unitCoeff p n) := by
  by_cases hn : n = 0
  · subst n; simp [word_zero, index, unitCoeff]
  rw [word_step, digitTerm, MvPolynomial.algebraMap_eq, C_mul_X_pow_eq_monomial,
    polynomial_word (k+1) (n/p), monomial_mul_monomial]
  congr 1
  · conv_rhs => rw [index, dite_eq_left (less p n hn)]
  · conv_rhs => rw [unitCoeff, dite_eq_left (less p n hn)]
termination_by n
decreasing_by exact less p n hn

lemma digit_representative (n : ℕ) : (presentation p).symm (c p n) =
    mk p (monomial (index p 0 n) (unitCoeff p n)) := by
  rw [presentation_c, ← polynomial_word, map_word]; rfl

omit [Fact p.Prime] in
lemma admissible_coeff (m : ℕ →₀ ℕ) (hm : ∀ j, m j < p) {f : P p} (hf : f ∈ powers p) :
    f.coeff m = 0 := by
  by_contra e
  have hs : m ∈ f.support := MvPolynomial.mem_support_iff.mpr e
  have he : (Set.range fun i : ℕ => (X i : P p)^p) =
      (fun s => monomial s (1 : F p)) '' (Set.range fun i => single i p) := by
    ext z; simp only [Set.mem_range, Set.mem_image, X_pow_eq_monomial]; aesop
  rw [powers, he, mem_ideal_span_monomial_image] at hf
  obtain ⟨s, ⟨i, rfl⟩, hi⟩ := hf m hs
  exact (not_le.mpr (hm i)) (single_le_iff.mp hi)

@[no_expose] def read (n : ℕ) : D p →ₗ[F p] F p :=
  let I := (powers p).restrictScalars (F p)
  let get : T p →ₗ[F p] F p := I.liftQ (MvPolynomial.lcoeff (F p) (index p 0 n))
    (fun _ hf => admissible_coeff p _ (bounded p 0 n) hf)
  (unitCoeff p n)⁻¹ • get.comp (presentation p).symm.toLinearMap

lemma read_c (i j : ℕ) : read p i (c p j) = if i = j then 1 else 0 := by
  change (unitCoeff p i)⁻¹ * ((powers p).restrictScalars (F p)).liftQ (MvPolynomial.lcoeff (F p) _)
    (fun _ hf => admissible_coeff p _ (bounded p 0 i) hf) ((presentation p).symm (c p j)) = _
  rw [digit_representative]
  change _ * (monomial (index p 0 j) (unitCoeff p j) : P p).coeff (index p 0 i) = _
  by_cases h : i = j
  · subst j; simp [unit_ne]
  · simp [h, Ne.symm h, (index_injective p).eq_iff]

/-- **The divided powers in prime characteristic form a basis indexed by degree.** The
rank-one divided power algebra over the prime field has one basis element for every index.
In the polynomial presentation these are the bounded digit monomials scaled by units.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed pp. 286–287. -/
@[no_expose] def basis : Module.Basis ℕ (F p) (D p) := by
  apply Module.Basis.mk (v := c p)
  · rw [linearIndependent_iff']; intro s f h i hi
    have e := congrArg (read p i) h
    simp only [map_sum, map_smul, read_c, smul_eq_mul, mul_ite, mul_one, mul_zero, map_zero] at e
    simpa [hi] using e
  · intro a ht; clear ht; induction a using DividedPowerAlgebra.induction_on with
    | C a => simpa [c, DividedPowerAlgebra.dp_zero, Algebra.smul_def] using
        (Submodule.smul_mem (Submodule.span (F p) (Set.range (c p))) a
          (Submodule.subset_span (Set.mem_range_self 0)))
    | add u v hu hv => exact Submodule.add_mem _ hu hv
    | dp u n a hu =>
      have e : DividedPowerAlgebra.dp (F p) n a = a^n • c p n := by
        simpa [c] using (DividedPowerAlgebra.dp_smul (r := a) (n := n) (m := (1 : F p)))
      rw [e]; induction hu using Submodule.span_induction with
      | mem y hy => obtain ⟨j,rfl⟩ := hy; rw [mul_smul_comm, c, c, DividedPowerAlgebra.dp_mul]
                    rw [← Nat.cast_smul_eq_nsmul (F p)]
                    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
                      (Set.mem_range_self (j+n))))
      | zero => simp
      | add a b ha hb ea eb => rw [add_mul]; exact Submodule.add_mem _ ea eb
      | smul a b hb eb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ eb

lemma basis_c (i : ℕ) : basis p i = c p i := Module.Basis.mk_apply ..

end DividedPowerDigits
