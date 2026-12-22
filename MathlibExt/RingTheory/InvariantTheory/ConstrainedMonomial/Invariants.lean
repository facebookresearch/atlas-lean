/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.InvariantTheory.ConstrainedMonomial.Phases
import Mathlib.Tactic

/-!
# Fixed polynomials for constrained monomial substitutions
-/

@[expose] public noncomputable section
open MvPolynomial
namespace ConstrainedMonomial
variable {I F : Type*} [Fintype I] [Field F] {d q k : ℕ}

private def diagonal (a : I → rootsOfUnity d F) : MvPolynomial I F →ₐ[F] MvPolynomial I F :=
  aeval fun i => C (a i).val.val * X i

@[no_expose] def substitute (a : phases I F d q) (π : Equiv.Perm I) :
    MvPolynomial I F →ₐ[F] MvPolynomial I F := (diagonal a.val).comp (rename π)
lemma substitute_X (a : phases I F d q) (π : Equiv.Perm I) (i : I) :
    substitute a π (X i) = C (a.val (π i)).val.val * X (π i) := by simp [substitute, diagonal]

private lemma diag_monomial (a : I → rootsOfUnity d F) (m : I →₀ ℕ) (r : F) :
    diagonal a (monomial m r) = monomial m (r * (weight m a).val.val) := by
  rw [diagonal, aeval_monomial, monomial_eq]; classical
  simp only [algebraMap_eq, map_mul, mul_pow, ← map_pow, Finsupp.prod_mul, mul_assoc]
  congr 2
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [weight, map_prod]

private lemma diag_coeff (a : I → rootsOfUnity d F) (p : MvPolynomial I F) (m : I →₀ ℕ) :
    (diagonal a p).coeff m = p.coeff m * (weight m a).val.val := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r h j => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h, j, add_mul]
  | monomial t r => rw [diag_monomial, coeff_monomial, coeff_monomial]; split_ifs with e
                    · subst t; rfl
                    · rw [zero_mul]

omit [Fintype I] in
private lemma diag_one : diagonal (1 : I → rootsOfUnity d F) = AlgHom.id F _ := by
  ext1 i; simp [diagonal]

def fixed (I F : Type*) [Fintype I] [Field F] (d q : ℕ) : Subalgebra F (MvPolynomial I F) :=
  ⨅ (a : phases I F d q) (π : Equiv.Perm I), (substitute a π).equalizer (AlgHom.id F _)
lemma invariant_iff (p : MvPolynomial I F) : p ∈ fixed I F d q ↔
    ∀ (a : phases I F d q) (π : Equiv.Perm I), substitute a π p = p := by simp [fixed]

lemma split_invariance (p : MvPolynomial I F) : p ∈ fixed I F d q ↔
    p.IsSymmetric ∧ ∀ m ∈ p.support, ∀ a : phases I F d q, weight m a.val = 1 := by
  classical
  rw [invariant_iff]; constructor
  · intro h; constructor
    · intro π; simpa [substitute, diag_one] using h 1 π
    · intro m hm a
      have he := congrArg (fun f : MvPolynomial I F => f.coeff m) (h a 1)
      change (diagonal a.val (rename id p)).coeff m = _ at he
      rw [rename_id_apply, diag_coeff] at he
      apply Subtype.ext; apply Units.ext
      exact mul_left_cancel₀ (mem_support_iff.mp hm) (he.trans (mul_one _).symm)
  · rintro ⟨hp, h⟩ a π
    change diagonal a.val (rename π p) = p; rw [hp π]; ext m; rw [diag_coeff]
    by_cases hm : m ∈ p.support
    · rw [h m hm a]; simp
    · rw [notMem_support_iff.mp hm, zero_mul]

/-- **The fixed ring is detected by symmetry and common exponent residues.** Suppose a
field contains a primitive $d$th root, $d=qk$ with $q,k>0$, and there is at least one
variable. A formal polynomial is invariant under the product-constrained scalings and
permutations exactly when it is symmetric and each monomial of nonzero coefficient has
all exponents congruent modulo $d$ and divisible by $q$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.7, printed pp. 325–326, for the fixed ring over
the prime field. The coefficientwise criterion is derived here. -/
theorem fixed_iff [Nonempty I] (hk : 0 < k) {u : rootsOfUnity (q * k) F}
    (hu : IsPrimitiveRoot u (q * k)) (p : MvPolynomial I F) : p ∈ fixed I F (q * k) q ↔
    p.IsSymmetric ∧ ∀ m ∈ p.support, (∀ i j, m i % (q * k) = m j % (q * k)) ∧ ∀ i, q ∣ m i := by
  simp_rw [split_invariance, weight_trivial hk hu]

end ConstrainedMonomial
