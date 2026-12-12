/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Involutions in the finite general linear group by rank

Write an involution as `1 + B`. The equation `B² = -2 B` determines its action on its image `W`.
On a complement of `W` the remaining block is free in odd characteristic and must surject onto
`W` in characteristic two. Count by the dimension of `W`.
-/

namespace Matrix.InvolutionRankCount

open Module Function MathlibExt

private theorem card_inj (K A V : Type*) [Field K] [Finite K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Nat.card {f : A →ₗ[K] V // Injective f} =
      MathlibExt.gaussBinom (Nat.card K) (finrank K V) (finrank K A) *
        Nat.card (Matrix.GeneralLinearGroup (Fin (finrank K A)) K) := by
  classical
  let I := {f : A →ₗ[K] V // Injective f}
  let S (f : I) := LinearMap.range f.val
  have dim (f : I) : finrank K (S f) = finrank K A :=
    LinearMap.finrank_range_of_inj f.property
  let G := Matrix.GeneralLinearGroup (Fin (finrank K A)) K
  let aut : G ≃ (A ≃ₗ[K] A) :=
    (Matrix.GeneralLinearGroup.toLin' (Module.finBasis K A)).toEquiv.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K A).toEquiv
  let fiber (P : {P : Submodule K V // finrank K P = finrank K A}) :
      {f : I // S f = P.val} ≃ G := by
    let e : A ≃ₗ[K] P.val := LinearEquiv.ofFinrankEq _ _ P.property.symm
    let twist : (A ≃ₗ[K] A) ≃ (A ≃ₗ[K] P.val) := {
      toFun := fun g ↦ g.trans e
      invFun := fun h ↦ h.trans e.symm
      left_inv := fun g ↦ by ext x; simp
      right_inv := fun h ↦ by ext x; simp }
    let restrict : {f : I // S f = P.val} ≃ (A ≃ₗ[K] P.val) := {
      toFun := fun ⟨f, hf⟩ ↦ (LinearEquiv.ofInjective f.val f.property).trans
        (LinearEquiv.ofEq _ _ hf)
      invFun := fun h ↦ ⟨⟨P.val.subtype.comp h.toLinearMap,
        P.val.injective_subtype.comp h.injective⟩, by
          change LinearMap.range (P.val.subtype.comp h.toLinearMap) = P.val
          rw [LinearMap.range_comp_of_range_eq_top _ h.range, Submodule.range_subtype]⟩
      left_inv := fun _ ↦ by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ ↦ by ext x; rfl }
    exact restrict.trans (aut.trans twist).symm
  let split := Equiv.sigmaSubtypeFiberEquiv S (fun P ↦ finrank K P = finrank K A) dim
  rw [Nat.card_congr (split.symm.trans (Equiv.sigmaEquivProdOfEquiv fiber)), Nat.card_prod,
    Submodule.card_submodule_finrank_eq_gaussBinom]

private theorem card_surj (K U W : Type*) [Field K] [Finite K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card {f : U →ₗ[K] W // Function.Surjective f} =
      MathlibExt.gaussBinom (Nat.card K) (Module.finrank K U) (Module.finrank K W) *
        Nat.card (Matrix.GeneralLinearGroup (Fin (Module.finrank K W)) K) := by
  let d : (U →ₗ[K] W) ≃ (Dual K W →ₗ[K] Dual K U) := {
    toFun := LinearMap.dualMap
    invFun := fun g ↦ (evalEquiv K W).symm.toLinearMap.comp g.flip
    left_inv := fun f ↦ LinearMap.ext fun u ↦ (evalEquiv K W).symm_apply_apply (f u)
    right_inv := fun g ↦ LinearMap.ext fun w ↦ LinearMap.ext fun u ↦
      apply_evalEquiv_symm_apply K W w (g.flip u) }
  let e : {f : U →ₗ[K] W // Surjective f} ≃ {g : Dual K W →ₗ[K] Dual K U // Injective g} :=
    d.subtypeEquiv fun _ ↦ LinearMap.dualMap_injective_iff.symm
  rw [Nat.card_congr e, card_inj, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]

private abbrev Fixed {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) :=
  {B : V →ₗ[K] V // B.comp B = (-2 : K) • B ∧ LinearMap.range B = W}

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {W U : Submodule K V}

-- The quadratic equation forces the action on every vector in the image.
private lemma fixed_apply_image (B : Fixed W) (w : W) : B.1 w = (-2 : K) • (w : V) := by
  have hw : (w : V) ∈ LinearMap.range B.1 := B.2.2.symm ▸ w.2
  obtain ⟨v, hv⟩ := hw
  rw [← hv]
  exact LinearMap.congr_fun B.2.1 v

private def freeBlock (U : Submodule K V) (B : Fixed W) : U →ₗ[K] W :=
  (B.1.comp U.subtype).codRestrict W fun u ↦ B.2.2.le (LinearMap.mem_range_self B.1 (u : V))

private lemma fixed_apply_add (B : Fixed W) (w : W) (u : U) :
    B.1 ((w : V) + u) = ((-2 : K) • w + freeBlock U B u : W) := by
  rw [map_add, fixed_apply_image]
  rfl

-- Write an arbitrary map with the prescribed W-block in complement coordinates.
private noncomputable def assemble (hc : IsCompl W U) (f : U →ₗ[K] W) : V →ₗ[K] W :=
  (((-2 : K) • (LinearMap.id : W →ₗ[K] W)).coprod f).comp
    (W.prodEquivOfIsCompl U hc).symm.toLinearMap

private lemma assemble_add (hc : IsCompl W U) (f : U →ₗ[K] W) (w : W) (u : U) :
    assemble hc f ((w : V) + u) = (-2 : K) • w + f u := by
  let e := W.prodEquivOfIsCompl U hc
  change (((-2 : K) • (LinearMap.id : W →ₗ[K] W)).coprod f) (e.symm (e (w, u))) = _
  rw [e.symm_apply_apply]
  rfl

private lemma assemble_left (hc : IsCompl W U) (f : U →ₗ[K] W) (w : W) :
    assemble hc f w = (-2 : K) • w := by
  simpa using assemble_add hc f w 0

private lemma assemble_right (hc : IsCompl W U) (f : U →ₗ[K] W) (u : U) :
    assemble hc f u = f u := by
  simpa using assemble_add hc f 0 u

private def covers (f : U →ₗ[K] W) : Prop :=
  ∀ y : W, ∃ (w : W) (u : U), (-2 : K) • w + f u = y

private noncomputable def fixedOfBlock (hc : IsCompl W U) (f : U →ₗ[K] W) (hf : covers f) :
    Fixed W := by
  refine ⟨W.subtype.comp (assemble hc f), LinearMap.ext fun x ↦ ?_, le_antisymm ?_ ?_⟩
  · exact congrArg Subtype.val (assemble_left hc f (assemble hc f x))
  · rintro x ⟨v, rfl⟩
    exact (assemble hc f v).2
  · intro y hy
    obtain ⟨w, u, hu⟩ := hf ⟨y, hy⟩
    exact ⟨(w : V) + u, congrArg Subtype.val ((assemble_add hc f w u).trans hu)⟩

private noncomputable def fixedEquivBlocks (hc : IsCompl W U) :
    Fixed W ≃ {f : U →ₗ[K] W // covers f} where
  toFun B := ⟨freeBlock U B, by
    intro y
    have hy : (y : V) ∈ LinearMap.range B.1 := B.2.2.symm ▸ y.2
    obtain ⟨v, hv⟩ := hy
    obtain ⟨w, u, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc v
    exact ⟨w, u, Subtype.ext ((fixed_apply_add B w u).symm.trans hv)⟩⟩
  invFun f := fixedOfBlock hc f.1 f.2
  left_inv B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, u, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc v
    exact (congrArg Subtype.val (assemble_add hc (freeBlock U B) w u)).trans
      (fixed_apply_add B w u).symm
  right_inv f := Subtype.ext (LinearMap.ext fun u ↦ Subtype.ext
    (congrArg Subtype.val (assemble_right hc f.1 u)))

variable [FiniteDimensional K V]

private lemma fixed_odd (W : Submodule K V) (h : (2 : K) ≠ 0) :
    Nat.card (Fixed W) = Nat.card K ^ (finrank K W * (finrank K V - finrank K W)) := by
  obtain ⟨U, hc⟩ := Submodule.exists_isCompl W
  have allBlocks (f : U →ₗ[K] W) : covers f := by
    intro y
    refine ⟨(-2 : K)⁻¹ • y, 0, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr h), one_smul, map_zero, add_zero]
  rw [Nat.card_congr ((fixedEquivBlocks hc).trans (Equiv.subtypeUnivEquiv allBlocks)),
    Module.natCard_eq_pow_finrank (K := K) (V := U →ₗ[K] W), Module.finrank_linearMap,
    ← Submodule.finrank_add_eq_of_isCompl hc, Nat.add_sub_cancel_left, Nat.mul_comm]

private lemma fixed_two [Finite K] (W : Submodule K V) (h : (2 : K) = 0) :
    Nat.card (Fixed W) = MathlibExt.gaussBinom (Nat.card K) (finrank K V - finrank K W)
      (finrank K W) * Nat.card (Matrix.GeneralLinearGroup (Fin (finrank K W)) K) := by
  obtain ⟨U, hc⟩ := Submodule.exists_isCompl W
  have iffSurj (f : U →ₗ[K] W) : covers f ↔ Function.Surjective f := by
    simp [covers, h, Function.Surjective]
  rw [Nat.card_congr ((fixedEquivBlocks hc).trans (Equiv.subtypeEquivRight iffSurj)), card_surj,
    ← Submodule.finrank_add_eq_of_isCompl hc, Nat.add_sub_cancel_left]

private theorem card_shift (K : Type*) [Field K] (n r : ℕ) :
    Nat.card {A : Matrix.GeneralLinearGroup (Fin n) K //
      A ^ 2 = 1 ∧ ((A : Matrix (Fin n) (Fin n) K) - 1).rank = r} =
    Nat.card {B : (Fin n → K) →ₗ[K] (Fin n → K) //
      B.comp B = (-2 : K) • B ∧ Module.finrank K (LinearMap.range B) = r} := by
  let M := Matrix (Fin n) (Fin n) K
  have shift (X : M) : (X + 1) * (X + 1) = 1 ↔
      (toLin' X).comp (toLin' X) = (-2 : K) • toLin' X := by
    have expand : (X + 1) * (X + 1) = (X * X + (X + X)) + 1 := by
      simp [add_mul, mul_add, add_assoc]
    rw [← toLin'_mul, ← map_smul, toLin'.injective.eq_iff, neg_smul, two_smul]
    rw [expand, eq_neg_iff_add_eq_zero]
    simp
  let unit (X : M) (h : X * X = 1) : Matrix.GeneralLinearGroup (Fin n) K := ⟨X, X, h, h⟩
  apply Nat.card_congr
  refine {
    toFun := fun ⟨A, hA, hr⟩ ↦ ⟨toLin' ((A : M) - 1), (shift _).mp ?_, hr⟩
    invFun := fun ⟨B, hB, hr⟩ ↦ ?_
    left_inv := ?_
    right_inv := ?_ }
  · simpa [pow_two] using congrArg (fun U : Matrix.GeneralLinearGroup (Fin n) K ↦ (U : M)) hA
  · let X := LinearMap.toMatrix' B + 1
    have hX : X * X = 1 := (shift _).mpr (by simpa using hB)
    refine ⟨unit X hX, Units.ext ?_, ?_⟩
    · simpa [pow_two, unit] using hX
    · have h : toLin' (X - 1) = B := by simp [X]
      exact (congrArg (fun f : Module.End K (Fin n → K) ↦ Module.finrank K f.range) h).trans hr
  · intro A
    apply Subtype.ext
    apply Units.ext
    change LinearMap.toMatrix' (toLin' ((A.val : M) - 1)) + 1 = (A.val : M)
    simp
  · intro B
    apply Subtype.ext
    change toLin' ((LinearMap.toMatrix' B.val + 1) - 1) = B.val
    simp

private theorem count_by_image (K V : Type*) [Field K] [Finite K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (r c : ℕ)
    (h : ∀ W : Submodule K V, finrank K W = r → Nat.card (Fixed W) = c) :
    Nat.card {B : V →ₗ[K] V // B.comp B = (-2 : K) • B ∧ finrank K B.range = r} =
      gaussBinom (Nat.card K) (finrank K V) r * c := by
  classical
  let _ : Finite V := Module.finite_of_finite K
  let S := {B : V →ₗ[K] V // B.comp B = (-2 : K) • B ∧ finrank K B.range = r}
  let T := {W : Submodule K V // finrank K W = r}
  let F (B : S) : T := ⟨B.val.range, B.property.2⟩
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Finite (V →ₗ[K] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Finite S := by dsimp only [S]; infer_instance
  have card (W : T) : Nat.card {B : S // F B = W} = c := by
    rw [← h W.val W.property]
    apply Nat.card_congr
    exact {
      toFun := fun ⟨B, hB⟩ => ⟨B.val, B.property.1, congrArg Subtype.val hB⟩
      invFun := fun B => ⟨⟨B.val, B.property.1, by rw [B.property.2]; exact W.property⟩,
        Subtype.ext B.property.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma,
    Finset.sum_const_nat (fun W _ => card W), Finset.card_univ, Fintype.card_eq_nat_card]
  exact congrArg (· * c) (Submodule.card_submodule_finrank_eq_gaussBinom K V r)

end Matrix.InvolutionRankCount

namespace Matrix.GeneralLinearGroup

open Module MathlibExt Matrix.InvolutionRankCount

/-- **Counting involutions by the rank of $A-I$ in odd characteristic.** Let $K$ be a finite
field of odd characteristic with $q$ elements. For natural numbers $n,r$, the number of
$A\in\mathrm{GL}_n(K)$ with $A^2=I$ and $\operatorname{rank}(A-I)=r$ is
$\binom{n}{r}_q q^{r(n-r)}$ for $r\le n$, and zero for $r>n$. The identity is included.

Source: J. Fulman, R. Guralnick and D. Stanton, *Asymptotics of the number of involutions in
finite classical groups*, Journal of Group Theory 20 (2017), 871–902,
[DOI](https://doi.org/10.1515/jgth-2017-0011), read in
[arXiv:1602.03611v2](https://arxiv.org/pdf/1602.03611v2), §3, Proposition 3.1, p. 12,
states the total in odd characteristic as a sum of group-order ratios. The rank-specific
Gaussian-binomial formula, including dimension zero, is proved here. -/
public theorem natCard_sq_eq_one_rank_sub_one_of_two_ne_zero (K : Type*) [Field K] [Finite K]
    (h : (2 : K) ≠ 0) (n r : ℕ) :
    Nat.card {A : GeneralLinearGroup (Fin n) K // A ^ 2 = 1 ∧
      ((A : Matrix (Fin n) (Fin n) K) - 1).rank = r} =
        gaussBinom (Nat.card K) n r * Nat.card K ^ (r * (n - r)) := by
  rw [card_shift]
  have hc := count_by_image K (Fin n → K) r (Nat.card K ^ (r * (n - r))) (fun W hw => by
    rw [fixed_odd W h, hw, Module.finrank_fin_fun])
  simpa only [Module.finrank_fin_fun] using hc

/-- **Counting involutions by the rank of $A-I$ in characteristic two.** Let $K$ be a finite
field of characteristic two with $q$ elements. For natural numbers $n,r$, the number of
$A\in\mathrm{GL}_n(K)$ with $A^2=I$ and $\operatorname{rank}(A-I)=r$ is
$\binom{n}{r}_q\binom{n-r}{r}_q\prod_{i=0}^{r-1}(q^r-q^i)$ if $2r\le n$, and zero
otherwise. The product is the order of $\mathrm{GL}_r(K)$; the identity is included at $r=0$.

Source: J. Fulman, R. Guralnick and D. Stanton, *Asymptotics of the number of involutions in
finite classical groups*, Journal of Group Theory 20 (2017), 871–902,
[DOI](https://doi.org/10.1515/jgth-2017-0011), read in
[arXiv:1602.03611v2](https://arxiv.org/pdf/1602.03611v2), §3, Proposition 3.1, p. 12,
states the total in even characteristic as a sum of group-order ratios. The rank-specific
Gaussian-binomial formula, including dimension zero, is proved here. -/
public theorem natCard_sq_eq_one_rank_sub_one_of_two_eq_zero (K : Type*) [Field K] [Finite K]
    (h : (2 : K) = 0) (n r : ℕ) :
    Nat.card {A : GeneralLinearGroup (Fin n) K // A ^ 2 = 1 ∧
      ((A : Matrix (Fin n) (Fin n) K) - 1).rank = r} =
        gaussBinom (Nat.card K) n r * gaussBinom (Nat.card K) (n - r) r *
          ∏ i : Fin r, (Nat.card K ^ r - Nat.card K ^ i.val) := by
  classical
  let _ := Fintype.ofFinite K
  rw [card_shift]
  have hc := count_by_image K (Fin n → K) r (gaussBinom (Nat.card K) (n - r) r *
    Nat.card (GeneralLinearGroup (Fin r) K)) (fun W hw => by
      rw [fixed_two W h, hw, Module.finrank_fin_fun])
  simpa only [Module.finrank_fin_fun, Matrix.card_GL_field, Nat.card_eq_fintype_card (α := K),
    mul_assoc] using hc

end Matrix.GeneralLinearGroup
