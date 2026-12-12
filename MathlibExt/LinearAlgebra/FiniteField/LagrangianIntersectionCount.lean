/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality
import MathlibExt.Combinatorics.Enumerative.SubspaceCount

/-!
# Intersections of Lagrangians over finite fields

Fix the intersection with a reference Lagrangian, then count completions by extending a
partial totally isotropic subspace one vector at a time. Counting the pairs of a completion
and its next vector gives a factor of the field order raised to the remaining dimension.
-/

namespace LinearMap.BilinForm.LagrangianCount

open LinearMap (BilinForm)

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private abbrev Completion (B : LinearMap.BilinForm K V) (X W U : Submodule K V) :=
  {L : Submodule K V // B.IsLagrangian L ∧ L ⊓ X = W ∧ U ≤ L}

private abbrev Step (B : LinearMap.BilinForm K V) (X U : Submodule K V) :=
  {v : V // v ∈ B.orthogonal U ∧ v ∉ U ⊔ X}

/-- Count the same incidence by its completion or by its extension vector. -/
private def extensionEquiv (B : LinearMap.BilinForm K V) (X W U : Submodule K V)
    (hUX : U ⊓ X = W) :
    (Σ L : Completion B X W U, ↥((L.val : Set V) \ (U : Set V))) ≃
      (Σ v : Step B X U, Completion B X W (U ⊔ K ∙ v.val)) where
  toFun := fun ⟨L, v⟩ ↦ by
    obtain ⟨hLag, hLX, hUL⟩ := L.property
    have hWU : W ≤ U := hUX ▸ inf_le_left
    have hinter : (U ⊔ X) ⊓ L.val = U := by
      rw [sup_inf_assoc_of_le X hUL, inf_comm X, hLX, sup_eq_left.mpr hWU]
    have hnot : v.val ∉ U ⊔ X := fun hv ↦
      v.property.2 (hinter.le (show v.val ∈ (U ⊔ X) ⊓ L.val from ⟨hv, v.property.1⟩))
    exact ⟨⟨v.val, B.orthogonal_le hUL (hLag.isTotallyIsotropic v.property.1), hnot⟩,
      L.val, hLag, hLX, sup_le hUL ((Submodule.span_singleton_le_iff_mem ..).mpr v.property.1)⟩
  invFun := fun ⟨v, L⟩ ↦ by
    obtain ⟨hLag, hLX, hExt⟩ := L.property
    obtain ⟨hUL, hvL⟩ := sup_le_iff.mp hExt
    exact ⟨⟨L.val, hLag, hLX, hUL⟩, v.val, (Submodule.span_singleton_le_iff_mem ..).mp hvL,
      fun hv ↦ v.property.2 ((show U ≤ U ⊔ X from le_sup_left) hv)⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem extension_pairs [_root_.Finite K] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (X W U : Submodule K V) {n : ℕ}
    (hN : B.Nondegenerate) (hambient : finrank K V = 2 * n) (hUX : U ⊓ X = W) :
    letI : _root_.Finite V := Module.finite_of_finite K
    letI := Fintype.ofFinite (Step B X U)
    Nat.card (Completion B X W U) * ((Nat.card K) ^ n - (Nat.card K) ^ finrank K U) =
      ∑ v : Step B X U, Nat.card (Completion B X W (U ⊔ K ∙ v.val)) := by
  classical
  let _ : _root_.Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite (Step B X U)
  let _ := Fintype.ofFinite (Completion B X W U)
  have fiber (L : Completion B X W U) :
      Nat.card ↥((L.val : Set V) \ (U : Set V)) =
        (Nat.card K) ^ n - (Nat.card K) ^ finrank K U := by
    have hdim := ((isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hN).mp L.property.1).2
    have hL : finrank K L.val = n := by omega
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff (show (U : Set V) ⊆ L.val from L.property.2.2)]
    change Nat.card L.val - Nat.card U = _
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L.val),
      Module.natCard_eq_pow_finrank (K := K) (V := U), hL]
  calc
    _ = ∑ L : Completion B X W U, Nat.card ↥((L.val : Set V) \ (U : Set V)) := by
      simp [fiber, Nat.card_eq_fintype_card]
    _ = _ := (Nat.card_sigma.symm.trans (Nat.card_congr (extensionEquiv B X W U hUX))).trans
      Nat.card_sigma

private theorem card_step [Finite K] [FiniteDimensional K V] {B : BilinForm K V}
    {X U : Submodule K V} {n : ℕ} (hB : B.Nondegenerate) (hdim : finrank K V = 2 * n)
    (hX : B.IsLagrangian X) (hU : B.IsTotallyIsotropic U) :
    Nat.card (Step B X U) = (Nat.card K) ^ (2 * n - finrank K U) - (Nat.card K) ^ n := by
  have hXdim := ((isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hB).mp hX).2
  have hperp : B.orthogonal (U ⊔ X) = X ⊓ B.orthogonal U := calc
    _ = B.orthogonal U ⊓ B.orthogonal X := Submodule.orthogonalBilin_sup _ _
    _ = _ := by rw [show B.orthogonal X = X from hX, inf_comm]
  -- The two dimension sums share the same intersection, even when U and X meet.
  have hinter : U ⊓ (X ⊓ B.orthogonal U) = U ⊓ X := by
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hU)]
  have hcut : finrank K (B.orthogonal U ⊓ (U ⊔ X) : Submodule K V) = n := by
    rw [inf_comm, sup_inf_assoc_of_le X (show U ≤ B.orthogonal U from hU)]
    have h₁ := U.finrank_sup_add_finrank_inf_eq X
    have h₂ := U.finrank_sup_add_finrank_inf_eq (X ⊓ B.orthogonal U)
    rw [hinter] at h₂
    have h₃ := finrank_orthogonal hB (U ⊔ X)
    rw [hperp] at h₃
    have h₄ := Submodule.finrank_le (U ⊔ X)
    omega
  have : Finite V := Finite.of_injective _ (finBasis K V).equivFun.injective
  change ((B.orthogonal U : Set V) \ ((U ⊔ X : Submodule K V) : Set V)).ncard = _
  rw [Set.ncard_sdiff'']
  change Nat.card (B.orthogonal U) - Nat.card (B.orthogonal U ⊓ (U ⊔ X) : Submodule K V) = _
  rw [Module.natCard_eq_pow_finrank (K := K) (V := B.orthogonal U),
    Module.natCard_eq_pow_finrank (K := K) (V := ↥(B.orthogonal U ⊓ (U ⊔ X))),
    finrank_orthogonal hB, hdim, hcut]

open Submodule

private theorem extend_step {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.IsAlt) {X U : Submodule K V}
    (hU : B.IsTotallyIsotropic U) {v : V} (hv : v ∈ B.orthogonal U) (hout : v ∉ U ⊔ X) :
    let U' := U ⊔ K ∙ v
    B.IsTotallyIsotropic U' ∧ U' ⊓ X = U ⊓ X ∧ Module.finrank K U' = Module.finrank K U + 1 := by
  dsimp only
  have decomp {x : V} (hx : x ∈ U ⊔ K ∙ v) : ∃ u ∈ U, ∃ a : K, u + a • v = x := by
    obtain ⟨u, hu, w, hw, h⟩ := mem_sup.mp hx
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hw
    exact ⟨u, hu, a, h⟩
  refine ⟨isTotallyIsotropic_iff.mpr ?_, le_antisymm ?_ (inf_le_inf_right X le_sup_left),
    finrank_sup_span_singleton (fun h => hout (mem_sup_left h))⟩
  · intro x hx y hy
    obtain ⟨u, hu, a, rfl⟩ := decomp hx
    obtain ⟨w, hw, b, rfl⟩ := decomp hy
    have hvw : B v w = 0 := hB.isRefl w v (hv w hw)
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      isTotallyIsotropic_iff.mp hU u hu w hw, hv u hu, hvw, hB.self_eq_zero]
  · intro x hx
    obtain ⟨u, hu, a, rfl⟩ := decomp hx.1
    refine ⟨?_, hx.2⟩
    have hav : a • v ∈ U ⊔ X := by
      simpa using (U ⊔ X).sub_mem (mem_sup_right hx.2) (mem_sup_left hu)
    have ha : a = 0 := by
      by_contra h
      exact hout (((U ⊔ X).smul_mem_iff h).mp hav)
    simpa [ha] using hu

private theorem group_by_intersection [Finite K] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (X : Submodule K V) (n k C : ℕ)
    (hX : Module.finrank K X = n)
    (h : ∀ W : Submodule K V, W ≤ X → Module.finrank K W = k →
      Nat.card (Completion B X W W) = C) :
    Nat.card {L : Submodule K V // B.IsLagrangian L ∧
      Module.finrank K (L ⊓ X : Submodule K V) = k} =
      MathlibExt.gaussBinom (Nat.card K) n k * C := by
  classical
  let T := {L : Submodule K V // B.IsLagrangian L ∧ Module.finrank K (L ⊓ X : Submodule K V) = k}
  let I (L : T) : Set.Iic X := ⟨L.val ⊓ X, show L.val ⊓ X ≤ X from inf_le_right⟩
  let f (L : T) : Submodule K X := X.mapIic.symm (I L)
  have fiber_iff (L : T) (W : Submodule K X) :
      f L = W ↔ L.val ⊓ X = (X.mapIic W).val := by
    constructor
    · rintro rfl
      exact (congrArg Subtype.val (X.mapIic.apply_symm_apply (I L))).symm
    · intro heq
      apply X.mapIic.injective
      exact (X.mapIic.apply_symm_apply (I L)).trans (Subtype.ext heq)
  have dim (L : T) : Module.finrank K (f L) = k := by
    rw [← X.finrank_map_subtype_eq (f L)]
    change Module.finrank K (X.mapIic (f L)).val = k
    rw [← (fiber_iff L (f L)).mp rfl]
    exact L.property.2
  have fiber (W : {W : Submodule K X // Module.finrank K W = k}) :
      Nat.card {L : T // f L = W.val} = C := by
    have hW : Module.finrank K (X.mapIic W.val).val = k :=
      (X.finrank_map_subtype_eq W.val).trans W.property
    let e : {L : T // f L = W.val} ≃ Completion B X (X.mapIic W.val).val (X.mapIic W.val).val := {
      toFun := fun ⟨L, hL⟩ ↦ by
        have heq := (fiber_iff L W.val).mp hL
        exact ⟨L.val, L.property.1, heq, heq ▸ inf_le_left⟩
      invFun := fun ⟨L, hL, heq, _⟩ ↦
        ⟨⟨L, hL, heq ▸ hW⟩, (fiber_iff _ _).mpr heq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr e).trans (h _ (X.mapIic W.val).property hW)
  have : Finite V := Module.finite_of_finite K
  let := Fintype.ofFinite {W : Submodule K X // Module.finrank K W = k}
  have count := Nat.card_congr
    (Equiv.sigmaSubtypeFiberEquiv f (fun W ↦ Module.finrank K W = k) dim).symm
  rw [Nat.card_sigma, Finset.sum_const_nat (fun W _ ↦ fiber W), Finset.card_univ,
    Fintype.card_eq_nat_card, Submodule.card_submodule_finrank_eq_gaussBinom K X k, hX] at count
  exact count

private theorem close_step {q n s t c : ℕ} (hq : 1 < q) (hst : s + (t + 1) = n)
    (h : c * (q ^ n - q ^ s) = (q ^ (2 * n - s) - q ^ n) * q ^ (t + 1).choose 2) :
    c = q ^ (t + 2).choose 2 := by
  have hfac : q ^ (2 * n - s) - q ^ n = q ^ (t + 1) * (q ^ n - q ^ s) := by
    rw [Nat.mul_sub, ← pow_add, ← pow_add, show t + 1 + n = 2 * n - s by omega,
      show t + 1 + s = n by omega]
  have hc : (t + 2).choose 2 = (t + 1).choose 2 + (t + 1) := by
    exact (Nat.choose_succ_succ' (t + 1) 1).trans (by rw [Nat.choose_one_right, Nat.add_comm])
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (by omega : s < n)))
  rw [h, hfac, hc, pow_add q ((t + 1).choose 2) (t + 1)]
  ac_rfl

private theorem completion_count [Finite K] [FiniteDimensional K V] {B : LinearMap.BilinForm K V}
    (ha : B.IsAlt) (hN : B.Nondegenerate) {X : Submodule K V} (hX : B.IsLagrangian X)
    (W : Submodule K V) {n : ℕ} (hd : finrank K V = 2 * n) (t : ℕ) (U : Submodule K V)
    (hU : B.IsTotallyIsotropic U) (hUX : U ⊓ X = W) (htu : finrank K U + t = n) :
    Nat.card (Completion B X W U) = (Nat.card K) ^ (t + 1).choose 2 := by
  classical
  induction t generalizing U with
  | zero =>
    have hdim : finrank K U = n := by omega
    have hlag : B.IsLagrangian U :=
      (isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hN).mpr ⟨hU, by omega⟩
    have hcard : Nat.card (Completion B X W U) = 1 := by
      refine Nat.card_eq_one_iff_exists.mpr ⟨⟨U, hlag, hUX, le_rfl⟩, fun L => ?_⟩
      have hL := ((isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hN).mp L.prop.1).2
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq L.prop.2.2 (by omega)).symm
    simpa using hcard
  | succ t ih =>
    have : _root_.Finite V := Module.finite_of_finite K
    let _ := Fintype.ofFinite (Step B X U)
    have extend (v : Step B X U) : Nat.card (Completion B X W (U ⊔ K ∙ v.val)) =
        (Nat.card K) ^ (t + 1).choose 2 := by
      obtain ⟨his, hint, hr⟩ := extend_step ha hU v.prop.1 v.prop.2
      exact ih _ his (hint.trans hUX) (by omega)
    have h := extension_pairs B X W U hN hd hUX
    rw [Finset.sum_const_nat (fun v _ => extend v), Finset.card_univ, Fintype.card_eq_nat_card,
      card_step hN hd hX hU] at h
    exact close_step Finite.one_lt_card htu h

end LinearMap.BilinForm.LagrangianCount

namespace LinearMap.BilinForm

open Module LagrangianCount

/-- **Lagrangians of prescribed intersection dimension.** Let $X$ be a fixed Lagrangian in a
$2n$-dimensional vector space over $\mathbb F_q$ with a nondegenerate alternating bilinear
form. For $0\le k\le n$, the number of Lagrangians $L$ with $\dim(L\cap X)=k$ is

$$\binom{n}{k}_q\,q^{(n-k)(n-k+1)/2}.$$

Here Lagrangian means $L=L^\perp$. Alternation requires $B(v,v)=0$ for every $v$, also in
characteristic two. The count at $k=0$ is $q^{n(n+1)/2}$, and the count at $k=n$ is one.

Source: C. Worawannotai, *Dual polar graphs, the quantum algebra $U_q(\mathfrak{sl}_2)$,
and Leonard systems of dual $q$-Krawtchouk type*, Linear Algebra and its Applications 438
(2013), no. 1, 443–497, [DOI](https://doi.org/10.1016/j.laa.2012.08.016), read in
[arXiv:1205.2144v1](https://arxiv.org/pdf/1205.2144v1), §16, p. 35. For the symplectic
dual polar graph, distance is $n-\dim(L\cap X)$, and Lemma 16.1 gives the intersection
numbers (Brouwer–Cohen–Neumaier [4, p. 276 and Theorem 9.4.3], as attributed). The closed
count is derived here directly from subspace extensions, including $n=0,1,2$ beyond the
standing diameter assumption of §14, p. 27. -/
public theorem natCard_lagrangian_intersection (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (ha : B.IsAlt) (hN : B.Nondegenerate) (X : Submodule K V) (hX : B.IsLagrangian X)
    (n k : ℕ) (hd : finrank K V = 2 * n) (hk : k ≤ n) :
    Nat.card {L : Submodule K V // B.IsLagrangian L ∧ finrank K (L ⊓ X : Submodule K V) = k} =
      MathlibExt.gaussBinom (Nat.card K) n k * (Nat.card K) ^ (n - k + 1).choose 2 := by
  have hdim := ((isLagrangian_iff_isTotallyIsotropic_and_two_mul_finrank_eq hN).mp hX).2
  apply group_by_intersection B X n k _ (by omega)
  intro W hWX hW
  have his : B.IsTotallyIsotropic W :=
    hWX.trans (hX.isTotallyIsotropic.trans (B.orthogonal_le hWX))
  exact completion_count ha hN hX W hd (n - k) W his (inf_eq_left.mpr hWX) (by omega)

end LinearMap.BilinForm
