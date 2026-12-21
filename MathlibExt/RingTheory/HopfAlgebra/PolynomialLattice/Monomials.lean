/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Orders
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-!
# The marked integral basis and its scalar extensions
-/

public noncomputable section
open AddSubgroup Polynomial Module
open scoped TensorProduct
namespace PolynomialLattice

private def reader (r : ℕ → ℚ) (j : ℕ) : lattice r →+ ℚ :=
  (lcoeff ℚ j).toAddMonoidHom.comp (lattice r).subtype

private lemma read_gen (r : ℕ → ℚ) (i j : ℕ) : reader r j (generator r i) =
    if i = j then r i else 0 := coeff_monomial_apply

private lemma independent (r : ℕ → ℚ) (hr : ∀ i, r i ≠ 0) : LinearIndependent ℤ (generator r) := by
  apply linearIndependent_iff'.mpr; intro T z hz j hj
  have e := congrArg (reader r j) hz
  simp only [map_sum, map_zsmul, read_gen, map_zero] at e
  rw [Finset.sum_eq_single_of_mem j hj (fun i _ h => by simp [h]), ite_eq_left rfl,
    zsmul_eq_mul, mul_eq_zero] at e
  exact_mod_cast e.resolve_right (hr j)

private lemma spanning (r : ℕ → ℚ) : ⊤ ≤ Submodule.span ℤ (Set.range (generator r)) := by
  intro f _; choose z hz using fun n => mem_zmultiples_iff.mp (f.property n)
  have eq : f = ∑ n ∈ f.val.support, z n • generator r n := by
    apply Subtype.ext; change f.val = (lattice r).subtype _; rw [map_sum]
    conv_lhs => rw [f.val.as_sum_support]
    apply Finset.sum_congr rfl; intro n _
    change monomial n (f.val.coeff n) = z n • monomial n (r n)
    rw [smul_monomial, hz n]
  rw [eq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

def monomialBasis (r : ℕ → ℚ) (hr : ∀ i, r i ≠ 0) : Basis ℕ ℤ (lattice r) :=
  Basis.mk (independent r hr) (spanning r)
lemma basis_apply (r : ℕ → ℚ) (hr : ∀ i, r i ≠ 0) (n : ℕ) :
    monomialBasis r hr n = generator r n := Basis.mk_apply ..

/-- **The normalized monomials remain a basis after scalar extension.**
For the lattice with nonzero rational generators $r_n x^n$, extension of scalars from $\mathbb Z$
to a commutative ring $R$ has one basis vector $1\otimes r_n x^n$ in every monomial degree.

Source: Derived here for the reduction question posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma baseChange_basis (R : Type) [CommRing R] (r : ℕ → ℚ) (hr : ∀ i, r i ≠ 0) :
    ∃ b : Basis ℕ R (R ⊗[ℤ] lattice r), ∀ n, b n = 1 ⊗ₜ[ℤ] generator r n :=
  ⟨(monomialBasis r hr).baseChange R, fun n => by rw [Basis.baseChange_apply, basis_apply]⟩

variable {d : ℕ → ℕ} (h : Admissible d)
include h
lemma marked_product (i j : ℕ) :
    (generator (reciprocal d) i).val * (generator (reciprocal d) j).val =
      (productCoeff d i j : ℤ) • (generator (reciprocal d) (i + j)).val := by
  change monomial i _ * monomial j _ = _ • monomial (i + j) _
  rw [monomial_mul_monomial, smul_monomial]; congr 1; unfold reciprocal
  rw [zsmul_eq_mul]; push_cast
  have hn (n) : (d n : ℚ) ≠ 0 := by exact_mod_cast (h.pos n).ne'
  field_simp [hn]; norm_cast
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using (product_spec h i j).symm

lemma marked_coproduct (i j : ℕ) :
    ((delta (generator (reciprocal d) (i + j)).val).coeff i).coeff j =
      (coproductCoeff d i j : ℚ) * (reciprocal d i * reciprocal d j) := by
  rw [delta_read]; change _ * (monomial (i + j) _).coeff (i + j) = _
  rw [coeff_monomial_same]; unfold reciprocal
  have hn (n) : (d n : ℚ) ≠ 0 := by exact_mod_cast (h.pos n).ne'
  field_simp [hn]; norm_cast
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using (coproduct_spec h i j).symm

end PolynomialLattice
