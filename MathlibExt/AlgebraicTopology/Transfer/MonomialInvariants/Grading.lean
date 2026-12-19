/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.Transfer.MonomialInvariants.Presentation

/-!
# Reading the grading in the elementary-power presentation

Use half the cohomological degree, so the original degree-two variables have weight one.
-/

public noncomputable section
open MvPolynomial
namespace MonomialTransfer

abbrev weight (d : ℕ) {n : ℕ} (j : Fin n) := (j.val + 1) * d
variable (F : Type*) [Field F] (n d : ℕ)
abbrev polys := generators (Fin n) F d (Fintype.card_fin n)

private lemma mono_grade (hd : 0 < d) (m : Fin n →₀ ℕ) (r : F) :
    (polys F n d (monomial m r)).IsHomogeneous (Finsupp.weight (weight d) m) := by
  classical
  rw [monomial_eq, map_mul, show polys F n d (C r) = C r from (polys F n d).commutes r]
  apply IsHomogeneous.C_mul
  unfold Finsupp.prod; rw [map_prod]; change IsHomogeneous _ (∑ i ∈ m.support, _)
  apply IsHomogeneous.prod; intro i _; rw [map_pow]
  have h := (generator_degrees (Fin n) F d (Fintype.card_fin n) hd i).2.1.pow (m i)
  simpa [weight, Nat.mul_comm] using h

/-- **The elementary-power substitution commutes with graded projection.** Projecting a
polynomial in the elementary generators to weight $t$ and then substituting is the same as
substituting first and taking the ordinary homogeneous part of degree $t$. The input weights
are $d,2d,\ldots,nd$, and these weights double in cohomology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.6, printed p. 325, for the generator degrees. The
identity on projections of arbitrary polynomials over a field is derived here. -/
theorem component (hd : 0 < d) (q : P (Fin n) F) (t : ℕ) :
    homogeneousComponent t (polys F n d q) =
      polys F n d (weightedHomogeneousComponent (weight d) t q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add q r h k => simp only [map_add, h, k]
  | monomial m a =>
    rw [homogeneousComponent_of_mem (mono_grade F n d hd m a),
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial (weight d) m a rfl)]
    split_ifs <;> simp

lemma graded_iff (hd : 0 < d) (q : P (Fin n) F) (t : ℕ) : (polys F n d q).IsHomogeneous t ↔
    q.IsWeightedHomogeneous (weight d) t := by
  have hinj : Function.Injective (polys F n d) := (expand_injective hd).comp
    (Subtype.val_injective.comp (esymmAlgEquiv (Fin n) F (Fintype.card_fin n)).injective)
  constructor
  · intro h; have eq := component F n d hd q t
    rw [homogeneousComponent_of_mem h, ite_eq_left rfl] at eq
    exact hinj eq ▸ weightedHomogeneousComponent_isWeightedHomogeneous t q
  · intro h; have eq := component F n d hd q t
    rw [weightedHomogeneousComponent_eq_self h] at eq
    exact eq ▸ homogeneousComponent_isHomogeneous t (polys F n d q)

end MonomialTransfer
