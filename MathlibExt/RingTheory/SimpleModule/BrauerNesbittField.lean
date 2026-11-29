/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BrauerNesbitt
public import MathlibExt.RingTheory.SimpleModule.SeparatingElement
public import MathlibExt.RingTheory.TensorProduct.BaseChangeModule
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.FiniteLength

/-!
# The Brauer–Nesbitt theorem over an arbitrary field

* `Module.End.charpoly_eq_of_charpoly_eq_of_span_eq_top`: over an algebraically closed field, two
  modules of finite dimension on which the elements of a spanning set of the algebra have the same
  characteristic polynomials give every element of the algebra the same characteristic polynomial;
* `Module.End.charpoly_eq_of_charpoly_eq_of_span_eq_top_baseChange`: the same over any field,
  through an algebraic closure;
* `IsSemisimpleModule.nonempty_linearEquiv_of_charpoly_eq`: two semisimple modules of finite
  dimension over a field `k`, for a `k`-algebra `A`, on which the elements of a spanning set of `A`
  have the same characteristic polynomials are isomorphic.

The last statement is proved by induction on the dimension: a simple submodule `S` of the first
module also occurs in the second, since otherwise an element of `A` acting as the identity on `S`
and as `0` on every simple summand of the second module
(`IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero`) would have the eigenvalue `1` on the first
module and not on the second; then `S` cancels.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Theorem 2.4.6 and its proof, p. 36, and Remark 2.4.7, pp. 36–37.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

namespace Module.End

/-- **Equal characteristic polynomials on a spanning set, over an algebraically closed field.** Let
`K` be an algebraically closed field, `B` a `K`-algebra, `M` and `N` two `B`-modules of finite
dimension over `K`, and `Y ⊆ B` a subset spanning `B` over `K`. If every `b ∈ Y` has the same
characteristic polynomial on `M` and on `N`, then so does every `b ∈ B`: the two modules have the
same composition factors (`exists_equiv_compositionSeries_of_charpoly_eq`), and the characteristic
polynomials are the products over them (`charpoly_eq_prod_compositionSeries`). -/
theorem charpoly_eq_of_charpoly_eq_of_span_eq_top {K B M N : Type*} [Field K] [IsAlgClosed K]
    [Ring B] [Algebra K B] [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower K B M]
    [FiniteDimensional K M] [AddCommGroup N] [Module B N] [Module K N] [IsScalarTower K B N]
    [FiniteDimensional K N] {Y : Set B} (hY : Submodule.span K Y = ⊤)
    (h : ∀ b ∈ Y, (DistribSMul.toLinearMap K M b).charpoly =
      (DistribSMul.toLinearMap K N b).charpoly) (b : B) :
    (DistribSMul.toLinearMap K M b).charpoly = (DistribSMul.toLinearMap K N b).charpoly := by
  have : IsNoetherian B M := isNoetherian_of_tower K inferInstance
  have : IsArtinian B M := isArtinian_of_tower K inferInstance
  have : IsNoetherian B N := isNoetherian_of_tower K inferInstance
  have : IsArtinian B N := isArtinian_of_tower K inferInstance
  obtain ⟨s, hs₀, hs⟩ := exists_compositionSeries_of_isNoetherian_isArtinian B M
  obtain ⟨t, ht₀, ht⟩ := exists_compositionSeries_of_isNoetherian_isArtinian B N
  obtain ⟨σ, hσ⟩ := exists_equiv_compositionSeries_of_charpoly_eq hY h s hs₀ hs t ht₀ ht
  rw [charpoly_eq_prod_compositionSeries s hs₀ hs b, charpoly_eq_prod_compositionSeries t ht₀ ht b]
  exact Fintype.prod_equiv σ _ _ fun i => charpoly_eq_of_linearEquiv (hσ i).some b

open scoped TensorProduct TensorProduct.BaseChange in
/- The action of `1 ⊗ a` on `K ⊗[k] V` is the base change of the action of `a` on `V`. -/
private theorem toLinearMap_one_tmul {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (a : A) :
    DistribSMul.toLinearMap K (K ⊗[k] V) ((1 : K) ⊗ₜ[k] a) =
      (DistribSMul.toLinearMap k V a).baseChange K := by
  refine LinearMap.ext fun m => ?_
  induction m using TensorProduct.inductionOn with
  | tmul c x =>
    change ((1 : K) ⊗ₜ[k] a) • (c ⊗ₜ[k] x : K ⊗[k] V) = _
    rw [TensorProduct.BaseChange.tmul_smul_tmul, one_mul, LinearMap.baseChange_tmul]
    rfl
  | add u v hu hv => rw [map_add, map_add, hu, hv]

open scoped TensorProduct TensorProduct.BaseChange in
/-- **Equal characteristic polynomials on a spanning set, over any field.** Let `k` be a field,
`A` a `k`-algebra, `M` and `N` two `A`-modules of finite dimension over `k`, and `X ⊆ A` a subset
spanning `A` over `k`. If every `a ∈ X` has the same characteristic polynomial on `M` and on `N`,
then so does every `a ∈ A`. The proof extends scalars to an algebraic closure of `k`. -/
theorem charpoly_eq_of_charpoly_eq_of_span_eq_top_baseChange {k A M N : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [FiniteDimensional k M] [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
    [FiniteDimensional k N] {X : Set A} (hX : Submodule.span k X = ⊤)
    (h : ∀ a ∈ X, (DistribSMul.toLinearMap k M a).charpoly =
      (DistribSMul.toLinearMap k N a).charpoly) (a : A) :
    (DistribSMul.toLinearMap k M a).charpoly = (DistribSMul.toLinearMap k N a).charpoly := by
  let K := AlgebraicClosure k
  -- the elements `1 ⊗ a`, `a ∈ X`, span `K ⊗[k] A` (Mathlib's `Submodule.baseChange_span`)
  have hspan : Submodule.span K ((fun a : A => (1 : K) ⊗ₜ[k] a) '' X) = ⊤ := by
    have := (Submodule.baseChange_span (R := k) (M := A) K X).symm
    rw [hX, Submodule.baseChange_top] at this
    exact this
  have hK := charpoly_eq_of_charpoly_eq_of_span_eq_top (K := K) (B := K ⊗[k] A) (M := K ⊗[k] M)
    (N := K ⊗[k] N) hspan
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [toLinearMap_one_tmul (K := K) (V := M) a, toLinearMap_one_tmul (K := K) (V := N) a,
        LinearMap.charpoly_baseChange, LinearMap.charpoly_baseChange, h a ha])
    ((1 : K) ⊗ₜ[k] a)
  rw [toLinearMap_one_tmul (K := K) (V := M) a, toLinearMap_one_tmul (K := K) (V := N) a,
    LinearMap.charpoly_baseChange, LinearMap.charpoly_baseChange] at hK
  exact Polynomial.map_injective _ (algebraMap k K).injective hK

end Module.End

namespace IsSemisimpleModule

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/- The characteristic polynomial of `a` on a product is the product of the characteristic
polynomials. -/
private theorem charpoly_prod {X Y : Type*} [AddCommGroup X] [Module A X] [Module k X]
    [IsScalarTower k A X] [FiniteDimensional k X] [AddCommGroup Y] [Module A Y] [Module k Y]
    [IsScalarTower k A Y] [FiniteDimensional k Y] (a : A) :
    (DistribSMul.toLinearMap k (X × Y) a).charpoly =
      (DistribSMul.toLinearMap k X a).charpoly * (DistribSMul.toLinearMap k Y a).charpoly := by
  rw [← LinearMap.charpoly_prodMap]
  rfl

/- For a simple module `S` and finitely many simple modules `U i` none of which is isomorphic to
`S`, some element acts as the identity on `S` and as `0` on every `U i`. -/
private theorem exists_smul_eq_self_and_forall_smul_eq_zero {S : Type*} [AddCommGroup S]
    [Module A S] [Module k S] [IsScalarTower k A S] [FiniteDimensional k S] [IsSimpleModule A S]
    {n : ℕ} (U : Fin n → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
    [∀ i, Module k (U i)] [∀ i, IsScalarTower k A (U i)] [∀ i, FiniteDimensional k (U i)]
    [∀ i, IsSimpleModule A (U i)] (hU : ∀ i, IsEmpty (S ≃ₗ[A] U i)) :
    ∃ a : A, (∀ x : S, a • x = x) ∧ ∀ i, ∀ y : U i, a • y = 0 := by
  classical
  suffices ∀ s : Finset (Fin n), ∃ a : A, (∀ x : S, a • x = x) ∧ ∀ i ∈ s, ∀ y : U i, a • y = 0 by
    obtain ⟨a, h₁, h₂⟩ := this Finset.univ
    exact ⟨a, h₁, fun i => h₂ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun x => one_smul A x, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    obtain ⟨a, ha₁, ha₂⟩ := ih
    obtain ⟨b, hb₁, hb₂⟩ := IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero k (hU j)
    refine ⟨b * a, fun x => by rw [mul_smul, ha₁, hb₁], fun i hi y => ?_⟩
    rw [mul_smul]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hb₂ _
    · rw [ha₂ i hi y, smul_zero]

/- The induction on the dimension, for modules on which every element of `A` has the same
characteristic polynomial. -/
private theorem nonempty_linearEquiv_aux (n : ℕ) :
    ∀ {M N : Type*} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [FiniteDimensional k M] [IsSemisimpleModule A M] [AddCommGroup N] [Module A N]
      [Module k N] [IsScalarTower k A N] [FiniteDimensional k N] [IsSemisimpleModule A N],
      Module.finrank k M ≤ n →
      (∀ a : A, (DistribSMul.toLinearMap k M a).charpoly =
        (DistribSMul.toLinearMap k N a).charpoly) → Nonempty (M ≃ₗ[A] N) := by
  induction n with
  | zero =>
    intro M N _ _ _ _ _ _ _ _ _ _ _ _ hM h
    have hMN : Module.finrank k M = Module.finrank k N := by
      rw [← LinearMap.charpoly_natDegree (DistribSMul.toLinearMap k M (0 : A)), h 0,
        LinearMap.charpoly_natDegree]
    have : Subsingleton M := (Module.finrank_zero_iff (R := k)).1 (by omega)
    have : Subsingleton N := (Module.finrank_zero_iff (R := k)).1 (by omega)
    exact ⟨LinearEquiv.ofSubsingleton M N⟩
  | succ n ih =>
    intro M N _ _ _ _ _ _ _ _ _ _ _ _ hM h
    have hMN : Module.finrank k M = Module.finrank k N := by
      rw [← LinearMap.charpoly_natDegree (DistribSMul.toLinearMap k M (0 : A)), h 0,
        LinearMap.charpoly_natDegree]
    rcases subsingleton_or_nontrivial M with hMs | hMn
    · have : Subsingleton N := (Module.finrank_zero_iff (R := k)).1
        (by rw [← hMN]; exact (Module.finrank_zero_iff (R := k)).2 hMs)
      exact ⟨LinearEquiv.ofSubsingleton M N⟩
    obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule A M
    -- `S` occurs in `N`
    obtain ⟨T, ⟨eST⟩⟩ : ∃ T : Submodule A N, Nonempty (S ≃ₗ[A] T) := by
      by_contra! hno
      have : Module.Finite A N := Module.Finite.of_restrictScalars_finite k A N
      obtain ⟨m, U, eN, hU⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp A N
      obtain ⟨a, ha₁, ha₂⟩ := exists_smul_eq_self_and_forall_smul_eq_zero (k := k)
        (S := S) (fun i => U i) fun i => ⟨fun e => (hno (U i)).false e⟩
      have h0 : DistribSMul.toLinearMap k N a = 0 := by
        refine LinearMap.ext fun z => ?_
        change a • z = 0
        apply eN.injective
        rw [map_smul, map_zero]
        ext i
        rw [DFinsupp.smul_apply, ha₂, DFinsupp.zero_apply]
      have : Nontrivial S := IsSimpleModule.nontrivial A S
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      have heig : Module.End.HasEigenvalue (DistribSMul.toLinearMap k M a) 1 := by
        refine Module.End.hasEigenvalue_of_hasEigenvector (x := (x : M))
          (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, by simpa using hx⟩)
        change a • (x : M) = (1 : k) • (x : M)
        rw [one_smul, ← Submodule.coe_smul, ha₁]
      have hroot := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).1 heig
      rw [h a, h0, LinearMap.charpoly_zero] at hroot
      simp at hroot
    -- cancel `S`
    obtain ⟨M', hM'⟩ := exists_isCompl S
    obtain ⟨N', hN'⟩ := exists_isCompl T
    let eM := Submodule.prodEquivOfIsCompl S M' hM'
    let eN := Submodule.prodEquivOfIsCompl T N' hN'
    have hcp : ∀ a : A, (DistribSMul.toLinearMap k M' a).charpoly =
        (DistribSMul.toLinearMap k N' a).charpoly := fun a => by
      have hM := Module.End.charpoly_eq_of_linearEquiv (K := k) eM a
      have hN := Module.End.charpoly_eq_of_linearEquiv (K := k) eN a
      rw [charpoly_prod] at hM hN
      rw [← Module.End.charpoly_eq_of_linearEquiv (K := k) eST a] at hN
      refine mul_left_cancel₀ (LinearMap.charpoly_monic (DistribSMul.toLinearMap k S a)).ne_zero ?_
      rw [hM, hN, h a]
    have hdim : Module.finrank k M' ≤ n := by
      have := (eM.restrictScalars k).finrank_eq
      rw [Module.finrank_prod] at this
      have : Nontrivial S := IsSimpleModule.nontrivial A S
      have : 0 < Module.finrank k S := Module.finrank_pos
      omega
    obtain ⟨e'⟩ := ih hdim hcp
    exact ⟨eM.symm.trans ((eST.prodCongr e').trans eN)⟩

/-- **The Brauer–Nesbitt theorem for semisimple modules.** Let `k` be a field, `A` a `k`-algebra,
`M` and `N` two semisimple `A`-modules of finite dimension over `k`, and `X ⊆ A` a subset spanning
`A` over `k`. If every `a ∈ X` has the same characteristic polynomial on `M` and on `N`, then `M`
and `N` are isomorphic as `A`-modules.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.4.6 and its proof, p. 36, with Remark 2.4.7, pp. 36–37:
semisimple modules are determined by their composition factors. -/
theorem nonempty_linearEquiv_of_charpoly_eq {M N : Type*} [AddCommGroup M] [Module A M]
    [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] [IsSemisimpleModule A M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] [FiniteDimensional k N]
    [IsSemisimpleModule A N] {X : Set A} (hX : Submodule.span k X = ⊤)
    (h : ∀ a ∈ X, (DistribSMul.toLinearMap k M a).charpoly =
      (DistribSMul.toLinearMap k N a).charpoly) :
    Nonempty (M ≃ₗ[A] N) :=
  nonempty_linearEquiv_aux (k := k) _ le_rfl
    (Module.End.charpoly_eq_of_charpoly_eq_of_span_eq_top_baseChange hX h)

end IsSemisimpleModule
