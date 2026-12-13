/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePowers.Addition
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic

/-!
# Primitives in the polynomial bialgebra on one primitive generator
-/

public noncomputable section
open Polynomial TensorProduct
open scoped TensorProduct
namespace Polynomial.PrimitivePowers
variable {K A : Type*} [Field K] [CommRing A] [Bialgebra K A]

private lemma read_addition (f : K[X]) :
    aeval (X + C (X : K[X]) : K[X][X]) f = taylor X (f.map C) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial]; simp [taylor_apply, mul_comp, pow_comp]

private lemma read_inner (f : K[X]) : aeval (C (X : K[X]) : K[X][X]) f = C f :=
  AlgHom.congr_fun (Polynomial.algHom_ext (show aeval (C (X : K[X]) : K[X][X]) X =
    (CAlgHom (R := K) : K[X] →ₐ[K] K[X][X]) X by rw [aeval_X]; rfl)) f

lemma formal_iff_test (f : K[X]) : FormalAdditive f ↔
    aeval (X + C (X : K[X]) : K[X][X]) f =
      aeval (X : K[X][X]) f + aeval (C (X : K[X]) : K[X][X]) f := by
  rw [read_addition, read_inner]; rfl

lemma formal_of_primitive (e : K[X] ≃ₐ[K] A) (hx : Bialgebra.IsPrimitiveElem K (e X))
    {f : K[X]} (hf : Bialgebra.IsPrimitiveElem K (e f)) : FormalAdditive f := by
  let U : K[X][X] := X
  let V : K[X][X] := C X
  let α := (aeval U).comp e.symm.toAlgHom
  let β := (aeval V).comp e.symm.toAlgHom
  let ψ : A ⊗[K] A →ₐ[K] K[X][X] := Algebra.TensorProduct.lift α β (fun _ _ => Commute.all ..)
  have eq : (ψ.comp (Bialgebra.comulAlgHom K A)).comp e.toAlgHom = aeval (U + V) := by
    apply Polynomial.algHom_ext
    change ψ (Coalgebra.comul (R := K) (e X)) = _
    rw [hx.comul_eq_tmul_add_tmul, map_add]
    simp [ψ, α, β, add_comm]
  have h := AlgHom.congr_fun eq f
  change ψ (Coalgebra.comul (R := K) (e f)) = _ at h
  rw [hf.comul_eq_tmul_add_tmul, map_add] at h
  simp only [ψ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one, α, β,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
  apply (formal_iff_test f).mpr
  exact h.symm.trans (add_comm ..)

/-- **Primitives in a polynomial Hopf algebra have precisely Frobenius-power support.**
Let $K$ be a field of prime characteristic $p$. In a polynomial algebra on one primitive
indeterminate, a polynomial is primitive exactly when every monomial with nonzero
coefficient has exponent $p^i$ for some $i\geq 0$. This uses the ordinary tensor product
coproduct and includes the zero polynomial.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284. The field-general
formulation and transport across polynomial coordinates are derived here. -/
theorem primitive_iff (p : ℕ) [Fact p.Prime] [CharP K p] (e : K[X] ≃ₐ[K] A)
    (hx : Bialgebra.IsPrimitiveElem K (e X)) (f : K[X]) : Bialgebra.IsPrimitiveElem K (e f) ↔
    ∀ n, f.coeff n ≠ 0 → ∃ i : ℕ, n = p ^ i := by
  constructor
  · intro hf _ hn; exact powers_of_formal p (formal_of_primitive e hx hf) hn
  · intro hf
    let L : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
    let R : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
    have eval (φ : A →ₐ[K] A ⊗[K] A) : φ (e f) = aeval (φ (e X)) f :=
      (eval_unique (φ.comp e.toAlgHom) f).trans (aeval_def _ _).symm
    apply Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
    change (Bialgebra.comulAlgHom K A) (e f) = R (e f) + L (e f)
    rw [eval, eval R, eval L]
    apply Eq.trans _ (eval_add_of_powers p hf (R (e X)) (L (e X)))
    exact congrArg (fun t => aeval t f) hx.comul_eq_tmul_add_tmul

/-- **A power of the indeterminate is primitive exactly at a Frobenius exponent.**
In a polynomial bialgebra on a primitive generator $x$ over a field of characteristic
$p>0$, the element $x^n$ is primitive if and only if $n=p^i$ for some $i\geq0$.
This includes $n=1$ and excludes $n=0$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284.
The monomial criterion in these coordinates is derived here. -/
lemma generatorPower_iff (p : ℕ) [Fact p.Prime] [CharP K p] (e : K[X] ≃ₐ[K] A)
    (hx : Bialgebra.IsPrimitiveElem K (e X)) (n : ℕ) :
    Bialgebra.IsPrimitiveElem K ((e X) ^ n) ↔ ∃ i : ℕ, n = p ^ i := by
  rw [← map_pow, primitive_iff p e hx]; constructor
  · intro h; exact h n (by simp)
  · intro h j hj
    by_cases he : j = n
    · exact he ▸ h
    · simp [coeff_X_pow, he] at hj

/-- **The primitive-generator tensor identity detects exactly the Frobenius powers.**
For a polynomial $f$ in one indeterminate over a field of characteristic $p>0$, substitute
$x\otimes1+1\otimes x$ in the ordinary tensor square. The result equals
$f\otimes1+1\otimes f$ if and only if every exponent appearing in $f$ is a power of $p$.
No quotient by polynomial functions or by an upper degree bound is taken.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284. The field-general
tensor identity is derived here. -/
theorem tensor_iff (p : ℕ) [Fact p.Prime] [CharP K p] (f : K[X]) :
    aeval (X ⊗ₜ[K] (1 : K[X]) + (1 : K[X]) ⊗ₜ[K] X) f =
      f ⊗ₜ[K] 1 + 1 ⊗ₜ[K] f ↔ ∀ n, f.coeff n ≠ 0 → ∃ i : ℕ, n = p ^ i := by
  let L : K[X] →ₐ[K] K[X] ⊗[K] K[X] := Algebra.TensorProduct.includeLeft
  let R : K[X] →ₐ[K] K[X] ⊗[K] K[X] := Algebra.TensorProduct.includeRight
  constructor
  · intro ht n hn
    apply powers_of_formal p _ hn
    apply (formal_iff_test f).mpr
    let ψ : K[X] ⊗[K] K[X] →ₐ[K] K[X][X] := Algebra.TensorProduct.lift
      (aeval (X : K[X][X])) (aeval (C (X : K[X]) : K[X][X])) (fun _ _ => Commute.all ..)
    have h := congrArg ψ ht
    rw [← aeval_algHom_apply ψ] at h
    simpa [ψ] using h
  · intro h
    change aeval (L X + R X) f = L f + R f
    rw [eval_add_of_powers p h, aeval_algHom_apply L, aeval_algHom_apply R, aeval_X_left_apply]

end Polynomial.PrimitivePowers
