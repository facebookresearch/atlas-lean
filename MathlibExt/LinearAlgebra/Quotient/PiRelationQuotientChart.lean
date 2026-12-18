/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.PiRelationEndPairs
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual indexed relation quotient charts

The quotient chart is constructed from native original projections, their actual kernel and their surjectivity. It retains Ring generality for arbitrary index types; finite tensor interchange is treated separately.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Original projection to indexed component relation quotients.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i.

π_Π:Π_i N_i→_R Π_i C_i sends n to ([n_i])_i. Its kernel and surjectivity are earned on the original
modules.

Source: derived here.
-/
def piRelationProjection (A : ∀ i, P i →ₗ[R] N i) :
    (∀ i, N i) →ₗ[R] ∀ i, N i ⧸ LinearMap.range (A i) :=
  LinearMap.piMap (fun i => (LinearMap.range (A i)).mkQ)

/-- **Original indexed projection has exactly the original relation image.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i.

ker π_Π=range A_Π. Component range witnesses assemble into an actual element of Π_i P_i.

Source: derived here.
-/
theorem piRelationProjection_kernel (A : ∀ i, P i →ₗ[R] N i) :
    (piRelationProjection A).ker = LinearMap.range (LinearMap.piMap A) := by
  classical
  apply Submodule.ext
  intro n
  constructor
  · intro hn
    change piRelationProjection A n = 0 at hn
    have hi : ∀ i, ∃ p : P i, A i p = n i := by
      intro i
      apply (Submodule.Quotient.mk_eq_zero).mp
      exact congrFun hn i
    choose p hp using hi
    exact ⟨p, funext hp⟩
  · rintro ⟨p, hp⟩
    change piRelationProjection A n = 0
    funext i
    apply (Submodule.Quotient.mk_eq_zero).mpr
    exact ⟨p i, congrFun hp i⟩

/-- **Original indexed quotient projection is surjective.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i.

Every q∈Π_i C_i is π_Π(n) for an original representative n∈Π_i N_i. No finite-generation or
exact-products premise is used.

Source: derived here.
-/
theorem piRelationProjection_surjective (A : ∀ i, P i →ₗ[R] N i) :
    Function.Surjective (piRelationProjection A) := by
  classical
  intro q
  have hi : ∀ i, ∃ n : N i, (LinearMap.range (A i)).mkQ n = q i :=
    fun i => (LinearMap.range (A i)).mkQ_surjective (q i)
  choose n hn using hi
  exact ⟨n, funext hn⟩

/-- **Native first-isomorphism chart of the original indexed quotient.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i.

c_Π:C_Π≃_RΠ_i C_i is earned from ker π_Π=range A_Π and surjectivity of π_Π, using the native
quotient/kernel first isomorphism.

Source: derived here.
-/
def piRelationQuotientChart (A : ∀ i, P i →ₗ[R] N i) :
    ((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ≃ₗ[R]
      ∀ i, N i ⧸ LinearMap.range (A i) :=
  (Submodule.quotEquivOfEq _ _ (piRelationProjection_kernel A).symm) ≪≫ₗ
    (piRelationProjection A).quotKerEquivOfSurjective (piRelationProjection_surjective A)

/-- **Indexed quotient chart retains every original class.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i. Let n∈Π_i N_i.

c_Π([n])_i=[n_i].

Source: derived here.
-/
@[simp]
theorem piRelationQuotientChart_mk (A : ∀ i, P i →ₗ[R] N i) (n : ∀ i, N i) :
    piRelationQuotientChart A (Submodule.Quotient.mk n) =
      fun i => Submodule.Quotient.mk (n i) := by
  simp only [piRelationQuotientChart, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- **Indexed quotient chart intertwines the actual coupled End actions.**

Let R be a ring, I an index type, A_i:P_i→_R N_i maps of R-modules, A_Π=LinearMap.piMap A, C_Π=(Π_i
N_i)/range A_Π and C_i=N_i/range A_i. Let x_i∈relationEndPairs(A_i), b_Π=relationQuotientEnd(Φ(x))
and b_i=relationQuotientEnd(x_i).

c_Π∘b_Π=(Π_i b_i)∘c_Π on the actual original quotient, with every component End order retained.

Source: derived here.
-/
theorem piRelationQuotientChart_action (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    (piRelationQuotientChart A).toLinearMap.comp (relationQuotientEnd (piRelationPair A x)) =
      (LinearMap.piMap (fun i => relationQuotientEnd (x i))).comp
        (piRelationQuotientChart A).toLinearMap := by
  apply LinearMap.ext
  intro q
  obtain ⟨n, rfl⟩ := (LinearMap.range (LinearMap.piMap A)).mkQ_surjective q
  funext i
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    relationQuotientEnd_mk, piRelationQuotientChart_mk, piRelationPair_coefficient]
  rfl

end MathlibExt.PiRelationCoefficient
