/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowStar
public import MathlibExt.RingTheory.PoincareDuality.TensorDecomposition

/-!
# Tensor products of Chow rings of matroids

The proof of the hard Lefschetz theorem and the Hodge–Riemann relations for Chow rings of matroids
(K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Theorem 1.4, in the form of T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang,
*A semi-small decomposition of the Chow ring of a matroid*, Adv. Math. 409 (2022),
arXiv:2002.03341, Section 3) runs an induction over finite tensor products
`A*(M₁) ⊗ ⋯ ⊗ A*(M_k)` of Chow rings of matroids, graded by the tensor product grading, with the
tensor product degree, for classes `ℓ = ∑_j 1 ⊗ ⋯ ⊗ ℓ(c_j) ⊗ ⋯ ⊗ 1` with every `c_j` strictly
submodular. This file sets up this framework.

## Main definitions

* `ChowFactor α`: a finite loopless matroid on `α` with a natural number `rank` such that its
  rank is `rank + 1` (equivalently, with nonempty ground set: `ChowFactor.ofNonempty`).
* `chowData N`: the Chow ring of `N`, graded by `gradedPiece`, of dimension `N.rank`, with the
  degree map `chowDegree`, as a `GradedPDData`.
* `chowList L`: the tensor product `chowData N₁ ⊗ (chowData N₂ ⊗ ⋯ ⊗ (chowData N_k ⊗ 𝟙))` of
  the list `L = [N₁, …, N_k]`.
* `ChowPD α`: Poincaré duality for the Chow rings of all finite loopless matroids on `α`.
* `IsAmple L ℓ`: `ℓ` is a sum `∑_j 1 ⊗ ⋯ ⊗ ℓ(c_j) ⊗ ⋯ ⊗ 1` with every `c_j` strictly submodular
  for the `j`-th matroid.
* `ChowGen L`, `chowGen L`: the generators `1 ⊗ ⋯ ⊗ x_F ⊗ ⋯ ⊗ 1` of `chowList L`.

## Main results

* `isPD_chowList`: given `ChowPD α`, every `chowList L` is a Poincaré duality algebra.
* `IsAmple.mem_grading_one`, `IsAmple.exists_pos`: an ample class has degree one and is a
  positive combination of the generators; `chowList_grading_succ_le_span`: the generators
  generate `chowList L` in the sense used by
  `IsPoincareDualityAlgebra.hardLefschetz_of_localHodgeRiemann`.
* `hodgeRiemann_ellClass_of_chowList_singleton`: the Hodge–Riemann relations for the ample classes
  of `chowList [N]` give the Hodge–Riemann relations of `A*(N)` for every strictly submodular
  class `ℓ(c)`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matroid.Chow

open TensorProduct MathlibExt.RingTheory.PoincareDuality

universe u

variable {α : Type u}

/-- **A factor of a tensor product of Chow rings.** A finite loopless matroid on `α` together with
a natural number `rank` such that the rank of the matroid is `rank + 1`; its Chow ring is a
Poincaré duality algebra of dimension `rank`. -/
structure ChowFactor (α : Type u) where
  /-- The matroid. -/
  matroid : _root_.Matroid α
  /-- The matroid is finite. -/
  [finite : matroid.Finite]
  /-- The matroid is loopless. -/
  [loopless : matroid.Loopless]
  /-- The rank of the matroid minus one. -/
  rank : ℕ
  /-- The rank of the matroid is `rank + 1`. -/
  eRank_eq : matroid.eRank = rank + 1

attribute [instance] ChowFactor.finite ChowFactor.loopless

namespace ChowFactor

/-- A finite loopless matroid with nonempty ground set has rank `r + 1` for some `r : ℕ`. -/
theorem exists_eRank_eq_add_one (M : _root_.Matroid α) [M.Finite] [M.Loopless]
    (h : M.E.Nonempty) : M.eRank = ((M.eRank.toNat - 1 : ℕ) : ℕ∞) + 1 := by
  have htop : M.eRank ≠ ⊤ := (M.eRank_ne_top_iff).2 inferInstance
  have h1 : 1 ≤ M.eRank := by
    simpa [_root_.Matroid.eRk_ground] using M.one_le_eRk_of_nonempty h subset_rfl
  rw [← ENat.natCast_toNat htop] at h1 ⊢
  have : 1 ≤ M.eRank.toNat := by exact_mod_cast h1
  simp only [ENat.toNat_natCast]
  exact_mod_cast (by omega : M.eRank.toNat = M.eRank.toNat - 1 + 1)

/-- The factor attached to a finite loopless matroid with nonempty ground set, with `rank` its
rank minus one. -/
noncomputable abbrev ofNonempty (M : _root_.Matroid α) [M.Finite] [M.Loopless] (h : M.E.Nonempty) :
    ChowFactor α where
  matroid := M
  rank := M.eRank.toNat - 1
  eRank_eq := exists_eRank_eq_add_one M h

/-- A finite type structure on the nonempty proper flats of the matroid of a factor. -/
noncomputable instance (N : ChowFactor α) : Fintype (ProperFlat N.matroid) :=
  Fintype.ofFinite _

end ChowFactor

/-- **The Chow ring of a factor as a bundled graded algebra.** The Chow ring `A*(N)_ℝ`, graded by
`gradedPiece`, of dimension `N.rank`, with the degree map `chowDegree`. -/
noncomputable abbrev chowData (N : ChowFactor α) : GradedPDData.{u} where
  carrier := ChowRing N.matroid
  grading := gradedPiece N.matroid
  dim := N.rank
  deg := chowDegree N.matroid N.eRank_eq

/-- **Tensor product of the Chow rings of a list of factors.** For `L = [N₁, …, N_k]`, the
bundled graded algebra `chowData N₁ ⊗ (chowData N₂ ⊗ ⋯ ⊗ (chowData N_k ⊗ 𝟙))`; the empty list
gives the unit. -/
noncomputable abbrev chowList (L : List (ChowFactor α)) : GradedPDData.{u} :=
  List.rec GradedPDData.unit (fun N _ B => (chowData N).tensor B) L

/-- `chowList [] = 𝟙`. -/
theorem chowList_nil : chowList ([] : List (ChowFactor α)) = GradedPDData.unit :=
  rfl

/-- `chowList (N :: L) = chowData N ⊗ chowList L`. -/
theorem chowList_cons (N : ChowFactor α) (L : List (ChowFactor α)) :
    chowList (N :: L) = (chowData N).tensor (chowList L) :=
  rfl

/-- The dimension of `chowList L` is the sum of the `rank` fields of the factors. -/
theorem dim_chowList (L : List (ChowFactor α)) : (chowList L).dim = (L.map (·.rank)).sum := by
  induction L with
  | nil => rfl
  | cons N L ih =>
    change N.rank + (chowList L).dim = _
    rw [ih, List.map_cons, List.sum_cons]

/-- **Poincaré duality for the Chow rings of all finite loopless matroids on `α`**
(Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Theorem 6.19): for every finite loopless matroid `N` of rank `s + 1`, the Chow ring
graded by `gradedPiece` with the degree map `chowDegree` is a Poincaré duality algebra of
dimension `s`. -/
def ChowPD (α : Type u) : Prop :=
  ∀ (N : _root_.Matroid α) [N.Finite] [N.Loopless] (s : ℕ) (hs : N.eRank = s + 1),
    IsPoincareDualityAlgebra (gradedPiece N) s (chowDegree N hs)

/-- Given `ChowPD α`, the Chow ring of a factor is a Poincaré duality algebra. -/
theorem isPD_chowData (hPD : ChowPD α) (N : ChowFactor α) : (chowData N).IsPD :=
  hPD N.matroid N.rank N.eRank_eq

/-- Given `ChowPD α`, every `chowList L` is a Poincaré duality algebra of dimension
`(chowList L).dim`. -/
theorem isPD_chowList (hPD : ChowPD α) (L : List (ChowFactor α)) : (chowList L).IsPD := by
  induction L with
  | nil => exact GradedPDData.isPD_unit
  | cons N L ih => exact (isPD_chowData hPD N).tensor ih

/-- `1` lies in the degree `0` piece of `chowList L`. -/
theorem one_mem_chowList_grading_zero (L : List (ChowFactor α)) :
    (1 : (chowList L).carrier) ∈ (chowList L).grading 0 := by
  induction L with
  | nil =>
    change (1 : ULift.{u} ℝ) ∈ GradedPDData.unitGradingULift.{u} 0
    simp [GradedPDData.unitGradingULift]
  | cons N L ih =>
    change (1 : ChowRing N.matroid ⊗[ℝ] (chowList L).carrier) ∈
      tensorGrading (gradedPiece N.matroid) (chowList L).grading (0 + 0)
    rw [Algebra.TensorProduct.one_def]
    exact tmul_mem_tensorGrading (one_mem_gradedPiece_zero N.matroid) ih

/-! ### Ample classes -/

/-- **Ample classes of `chowList L`.** `IsAmple L ℓ` holds if `ℓ = ∑_j 1 ⊗ ⋯ ⊗ ℓ(c_j) ⊗ ⋯ ⊗ 1`
with `c_j` strictly submodular for the `j`-th factor: for the empty list `ℓ = 0`, and for `N :: L`,
`ℓ = ℓ(c) ⊗ 1 + 1 ⊗ ℓ'` with `c` strictly submodular for `N` and `ℓ'` ample for `L`. -/
inductive IsAmple : (L : List (ChowFactor α)) → (chowList L).carrier → Prop
  /-- `0` is the ample class of the empty list. -/
  | nil : IsAmple [] 0
  /-- `ℓ(c) ⊗ 1 + 1 ⊗ ℓ'` is ample for `N :: L` if `c` is strictly submodular for `N` and `ℓ'`
  is ample for `L`. -/
  | cons {N : ChowFactor α} {L : List (ChowFactor α)} {c : Set α → ℝ}
      {ℓ : (chowList L).carrier} (hc : IsStrictlySubmodular N.matroid c) (hℓ : IsAmple L ℓ) :
      IsAmple (N :: L) (ellClass N.matroid c ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓ)

/-- An ample class has degree one. -/
theorem IsAmple.mem_grading_one {L : List (ChowFactor α)} {ℓ : (chowList L).carrier}
    (h : IsAmple L ℓ) : ℓ ∈ (chowList L).grading 1 := by
  induction h with
  | nil => exact zero_mem _
  | @cons N L c ℓ hc hℓ ih =>
    have h₁ : ellClass N.matroid c ⊗ₜ[ℝ] (1 : (chowList L).carrier) ∈
        tensorGrading (gradedPiece N.matroid) (chowList L).grading (1 + 0) :=
      tmul_mem_tensorGrading (ellClass_mem_gradedPiece_one N.matroid c)
        (one_mem_chowList_grading_zero L)
    have h₂ : (1 : ChowRing N.matroid) ⊗ₜ[ℝ] ℓ ∈
        tensorGrading (gradedPiece N.matroid) (chowList L).grading (0 + 1) :=
      tmul_mem_tensorGrading (one_mem_gradedPiece_zero N.matroid) ih
    exact add_mem h₁ h₂

/-- Every list has an ample class. -/
theorem exists_isAmple (L : List (ChowFactor α)) : ∃ ℓ, IsAmple L ℓ := by
  induction L with
  | nil => exact ⟨0, IsAmple.nil⟩
  | cons N L ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    exact ⟨_, IsAmple.cons (isStrictlySubmodular_ncard_mul_ncard_diff N.matroid) hℓ⟩

/-! ### Generators -/

/-- **The index type of the generators of `chowList L`.** For `L = [N₁, …, N_k]`, the disjoint
union of the types of nonempty proper flats of `N₁, …, N_k`. -/
def ChowGen : List (ChowFactor α) → Type u
  | [] => PEmpty
  | N :: L => ProperFlat N.matroid ⊕ ChowGen L

/-- The generators of `chowList L` form a finite type. -/
noncomputable instance instFintypeChowGen : (L : List (ChowFactor α)) → Fintype (ChowGen L)
  | [] => inferInstanceAs (Fintype PEmpty)
  | N :: L =>
    letI := instFintypeChowGen L
    inferInstanceAs (Fintype (ProperFlat N.matroid ⊕ ChowGen L))

instance isEmpty_chowGen_nil : IsEmpty (ChowGen ([] : List (ChowFactor α))) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- **The generators of `chowList L`.** For `L = [N₁, …, N_k]` and a nonempty proper flat `F` of
`N_j`, the element `1 ⊗ ⋯ ⊗ x_F ⊗ ⋯ ⊗ 1` with `x_F` in the `j`-th slot. -/
noncomputable def chowGen : (L : List (ChowFactor α)) → ChowGen L → (chowList L).carrier
  | [], g => PEmpty.elim g
  | N :: L, Sum.inl F => (x N.matroid F ⊗ₜ[ℝ] 1 : ChowRing N.matroid ⊗[ℝ] (chowList L).carrier)
  | N :: L, Sum.inr g => (1 ⊗ₜ[ℝ] chowGen L g : ChowRing N.matroid ⊗[ℝ] (chowList L).carrier)

/-- The generator of `chowList (N :: L)` attached to a flat `F` of `N` is `x_F ⊗ 1`. -/
@[simp]
theorem chowGen_cons_inl (N : ChowFactor α) (L : List (ChowFactor α)) (F : ProperFlat N.matroid) :
    chowGen (N :: L) (Sum.inl F) =
      (x N.matroid F ⊗ₜ[ℝ] 1 : ChowRing N.matroid ⊗[ℝ] (chowList L).carrier) :=
  rfl

/-- The generator of `chowList (N :: L)` attached to a generator `g` of `chowList L` is
`1 ⊗ g`. -/
@[simp]
theorem chowGen_cons_inr (N : ChowFactor α) (L : List (ChowFactor α)) (g : ChowGen L) :
    chowGen (N :: L) (Sum.inr g) =
      (1 ⊗ₜ[ℝ] chowGen L g : ChowRing N.matroid ⊗[ℝ] (chowList L).carrier) :=
  rfl

/-- A sum over the generators of `chowList (N :: L)` splits into a sum over the flats of `N` and
a sum over the generators of `chowList L`. -/
theorem sum_chowGen_cons {β : Type*} [AddCommMonoid β] (N : ChowFactor α)
    (L : List (ChowFactor α)) (f : ChowGen (N :: L) → β) :
    ∑ g, f g = ∑ F : ProperFlat N.matroid, f (Sum.inl F) + ∑ g : ChowGen L, f (Sum.inr g) :=
  Fintype.sum_sum_type (α₁ := ProperFlat N.matroid) (α₂ := ChowGen L) f

/-- The generators of `chowList L` have degree one. -/
theorem chowGen_mem_grading_one : ∀ (L : List (ChowFactor α)) (g : ChowGen L),
    chowGen L g ∈ (chowList L).grading 1
  | [], g => PEmpty.elim g
  | N :: L, Sum.inl F =>
    (tmul_mem_tensorGrading (x_mem_gradedPiece_one N.matroid F)
      (one_mem_chowList_grading_zero L) : x N.matroid F ⊗ₜ[ℝ] (1 : (chowList L).carrier) ∈
        tensorGrading (gradedPiece N.matroid) (chowList L).grading (1 + 0))
  | N :: L, Sum.inr g =>
    (tmul_mem_tensorGrading (one_mem_gradedPiece_zero N.matroid)
      (chowGen_mem_grading_one L g) : (1 : ChowRing N.matroid) ⊗ₜ[ℝ] chowGen L g ∈
        tensorGrading (gradedPiece N.matroid) (chowList L).grading (0 + 1))

/-- **Ample classes are positive combinations of the generators.** If `ℓ` is ample for `L`, then
`ℓ = ∑_g c_g g` over the generators `g` of `chowList L` with every `c_g > 0`. -/
theorem IsAmple.exists_pos {L : List (ChowFactor α)} {ℓ : (chowList L).carrier}
    (h : IsAmple L ℓ) : ∃ c : ChowGen L → ℝ, (∀ g, 0 < c g) ∧ ℓ = ∑ g, c g • chowGen L g := by
  induction h with
  | nil => exact ⟨PEmpty.elim, fun g => PEmpty.elim g, (Fintype.sum_empty _).symm⟩
  | @cons N L c ℓ hc hℓ ih =>
    obtain ⟨cL, hcL, rfl⟩ := ih
    obtain ⟨c', -, heq, hpos⟩ := hc.exists_pos
    refine ⟨Sum.elim (fun F => c' F.1) cL, ?_, ?_⟩
    · rintro (F | g)
      · exact hpos F.1 F.2.1.subset_ground F.2.2.1 F.2.2.2
      · exact hcL g
    · rw [sum_chowGen_cons]
      simp only [Sum.elim_inl, Sum.elim_inr, chowGen_cons_inl, chowGen_cons_inr]
      rw [← heq, ellClass_eq_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- **Generation by the generators.** The degree `q + 1` piece of `chowList L` is spanned by the
products `g * a` of a generator `g` and an element `a` of degree `q`. -/
theorem chowList_grading_succ_le_span (L : List (ChowFactor α)) (q : ℕ) :
    (chowList L).grading (q + 1) ≤
      Submodule.span ℝ {z | ∃ g, ∃ a ∈ (chowList L).grading q, z = chowGen L g * a} := by
  induction L generalizing q with
  | nil =>
    change GradedPDData.unitGradingULift (q + 1) ≤ _
    simp [GradedPDData.unitGradingULift]
  | cons N L ih =>
    change tensorGrading (gradedPiece N.matroid) (chowList L).grading (q + 1) ≤ _
    rw [tensorGrading_le_iff]
    intro p p' a b hpp' ha hb
    rcases p with _ | p
    · rw [zero_add] at hpp'
      subst hpp'
      have hb' := ih q hb
      clear hb
      induction hb' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g, b', hb', rfl⟩ := hz
        refine Submodule.subset_span ⟨Sum.inr g, a ⊗ₜ[ℝ] b', ?_, ?_⟩
        · exact zero_add q ▸ tmul_mem_tensorGrading ha hb'
        · change a ⊗ₜ[ℝ] (chowGen L g * b') = (1 ⊗ₜ[ℝ] chowGen L g) * (a ⊗ₜ[ℝ] b')
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | zero => rw [tmul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [tmul_add]; exact add_mem hy hz
      | smul t y _ hy => rw [tmul_smul]; exact Submodule.smul_mem _ t hy
    · rw [gradedPiece_succ_eq_span] at ha
      have hq : p + p' = q := by omega
      clear hpp'
      induction ha using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨F, a', ha', rfl⟩ := hz
        refine Submodule.subset_span ⟨Sum.inl F, a' ⊗ₜ[ℝ] b, ?_, ?_⟩
        · exact hq ▸ tmul_mem_tensorGrading ha' hb
        · change (x N.matroid F * a') ⊗ₜ[ℝ] b = (x N.matroid F ⊗ₜ[ℝ] 1) * (a' ⊗ₜ[ℝ] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | zero => rw [zero_tmul]; exact zero_mem _
      | add y z _ _ hy hz => rw [add_tmul]; exact add_mem hy hz
      | smul t y _ hy => rw [← smul_tmul']; exact Submodule.smul_mem _ t hy

/-! ### One factor -/

/-- The isomorphism `chowList [N] = A*(N) ⊗ 𝟙 ≃ A*(N)` of bundled graded algebras. -/
noncomputable def chowListSingletonEquiv (N : ChowFactor α) :
    GradedPDData.Equiv (chowList [N]) (chowData N) :=
  GradedPDData.Equiv.tensorUnit (chowData N)

/-- The isomorphism `chowList [N] ≃ A*(N)` sends `a ⊗ t` to `t • a`. -/
theorem chowListSingletonEquiv_tmul (N : ChowFactor α) (a : ChowRing N.matroid)
    (t : ULift.{u} ℝ) :
    chowListSingletonEquiv N (a ⊗ₜ[ℝ] t : ChowRing N.matroid ⊗[ℝ] ULift.{u} ℝ) = t.down • a :=
  rfl

/-- **The Hodge–Riemann relations of one Chow ring from those of `chowList [N]`.** If
`chowList [N]` satisfies `HR(ℓ)` for every ample class `ℓ`, then `A*(N)` satisfies `HR(ℓ(c))` for
every strictly submodular `c`, with dimension `N.rank` and degree map `chowDegree`. -/
theorem hodgeRiemann_ellClass_of_chowList_singleton {N : ChowFactor α}
    (h : ∀ ℓ, IsAmple [N] ℓ → HodgeRiemann (chowList [N]).grading (chowList [N]).dim
      (chowList [N]).deg ℓ)
    {c : Set α → ℝ} (hc : IsStrictlySubmodular N.matroid c) :
    HodgeRiemann (gradedPiece N.matroid) N.rank (chowDegree N.matroid N.eRank_eq)
      (ellClass N.matroid c) := by
  have := ((chowListSingletonEquiv N).hodgeRiemann_iff _).1 (h _ (IsAmple.cons hc IsAmple.nil))
  convert this using 1
  change ellClass N.matroid c = chowListSingletonEquiv N (ellClass N.matroid c ⊗ₜ[ℝ] 1) +
    chowListSingletonEquiv N (1 ⊗ₜ[ℝ] 0)
  rw [chowListSingletonEquiv_tmul, chowListSingletonEquiv_tmul]
  simp

/-- **The Hodge–Riemann relations of the Chow ring of a matroid from those of a one-factor
tensor product.** Let `M` be a finite loopless matroid of rank `r + 1`. If `chowList [N]`, for the
factor `N` given by `M` and `r`, satisfies `HR(ℓ)` for every ample class `ℓ`, then for every
strictly submodular `c`, `A*(M)` satisfies `HR(ℓ(c))` in dimension `r` with the degree map
`chowDegree M hr`. -/
theorem hodgeRiemann_ellClass_of_isAmple (M : _root_.Matroid α) [M.Finite] [M.Loopless] {r : ℕ}
    (hr : M.eRank = r + 1)
    (h : ∀ ℓ, IsAmple [⟨M, r, hr⟩] ℓ →
      HodgeRiemann (chowList [⟨M, r, hr⟩]).grading (chowList [⟨M, r, hr⟩]).dim
        (chowList [⟨M, r, hr⟩]).deg ℓ)
    {c : Set α → ℝ} (hc : IsStrictlySubmodular M c) :
    HodgeRiemann (gradedPiece M) r (chowDegree M hr) (ellClass M c) :=
  hodgeRiemann_ellClass_of_chowList_singleton (N := ⟨M, r, hr⟩) h hc

/-! ### Permutation invariance -/

/-- `chowList L` satisfies the Hodge–Riemann relations `HR(ℓ)` for every ample class `ℓ`. -/
def AmpleHodgeRiemann (L : List (ChowFactor α)) : Prop :=
  ∀ ℓ, IsAmple L ℓ → HodgeRiemann (chowList L).grading (chowList L).dim (chowList L).deg ℓ

/-- `chowList L` satisfies the hard Lefschetz property `HL(ℓ)` for every ample class `ℓ`. -/
def AmpleHardLefschetz (L : List (ChowFactor α)) : Prop :=
  ∀ ℓ, IsAmple L ℓ → HardLefschetz (chowList L).grading (chowList L).dim ℓ

/-- The isomorphism `chowList (N₁ :: N₂ :: L) ≃ chowList (N₂ :: N₁ :: L)` exchanging the first two
factors. -/
noncomputable def chowListSwapEquiv (N₁ N₂ : ChowFactor α) (L : List (ChowFactor α)) :
    GradedPDData.Equiv (chowList (N₁ :: N₂ :: L)) (chowList (N₂ :: N₁ :: L)) :=
  ((GradedPDData.Equiv.tensorAssoc (chowData N₁) (chowData N₂) (chowList L)).symm.trans
    (GradedPDData.Equiv.tensorCongr (GradedPDData.Equiv.tensorComm _ _)
      (GradedPDData.Equiv.refl _))).trans
    (GradedPDData.Equiv.tensorAssoc (chowData N₂) (chowData N₁) (chowList L))

/-- The exchange of the first two factors sends `a ⊗ (b ⊗ c)` to `b ⊗ (a ⊗ c)`. -/
theorem chowListSwapEquiv_tmul (N₁ N₂ : ChowFactor α) (L : List (ChowFactor α))
    (a : ChowRing N₁.matroid) (b : ChowRing N₂.matroid) (c : (chowList L).carrier) :
    chowListSwapEquiv N₁ N₂ L
        (a ⊗ₜ[ℝ] (b ⊗ₜ[ℝ] c) : ChowRing N₁.matroid ⊗[ℝ] (ChowRing N₂.matroid ⊗[ℝ] _)) =
      (b ⊗ₜ[ℝ] (a ⊗ₜ[ℝ] c) : ChowRing N₂.matroid ⊗[ℝ] (ChowRing N₁.matroid ⊗[ℝ] _)) :=
  rfl

/-- An ample class of `chowList (N :: L)` is `ℓ(c) ⊗ 1 + 1 ⊗ ℓ'` with `c` strictly submodular for
`N` and `ℓ'` ample for `L`. -/
theorem IsAmple.cons_inv {N : ChowFactor α} {L : List (ChowFactor α)}
    {ℓ : (chowList (N :: L)).carrier} (h : IsAmple (N :: L) ℓ) :
    ∃ c : Set α → ℝ, ∃ ℓ' : (chowList L).carrier, IsStrictlySubmodular N.matroid c ∧
      IsAmple L ℓ' ∧ ℓ = (ellClass N.matroid c ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓ' :
        ChowRing N.matroid ⊗[ℝ] (chowList L).carrier) := by
  rcases h with _ | ⟨hc, h⟩
  exact ⟨_, _, hc, h, rfl⟩

/-- The exchange of the first two factors maps ample classes to ample classes. -/
theorem IsAmple.chowListSwap {N₁ N₂ : ChowFactor α} {L : List (ChowFactor α)}
    {ℓ : (chowList (N₁ :: N₂ :: L)).carrier} (h : IsAmple (N₁ :: N₂ :: L) ℓ) :
    IsAmple (N₂ :: N₁ :: L) (chowListSwapEquiv N₁ N₂ L ℓ) := by
  obtain ⟨c₁, ℓ₁, hc₁, h₁, rfl⟩ := h.cons_inv
  obtain ⟨c₂, ℓ₂, hc₂, h₂, rfl⟩ := h₁.cons_inv
  convert IsAmple.cons hc₂ (IsAmple.cons hc₁ h₂) using 1
  rw [show (1 : (chowList (N₂ :: L)).carrier) =
      ((1 : ChowRing N₂.matroid) ⊗ₜ[ℝ] (1 : (chowList L).carrier) :
        ChowRing N₂.matroid ⊗[ℝ] (chowList L).carrier) from rfl,
    show (1 : (chowList (N₁ :: L)).carrier) =
      ((1 : ChowRing N₁.matroid) ⊗ₜ[ℝ] (1 : (chowList L).carrier) :
        ChowRing N₁.matroid ⊗[ℝ] (chowList L).carrier) from rfl,
    tmul_add, map_add, map_add, chowListSwapEquiv_tmul, chowListSwapEquiv_tmul,
    chowListSwapEquiv_tmul, tmul_add]
  abel

/-- **Permutation invariance.** If `L'` is a permutation of `L`, then there is an isomorphism of
bundled graded algebras `chowList L ≃ chowList L'` mapping ample classes to ample classes. -/
theorem exists_equiv_of_perm {L L' : List (ChowFactor α)} (h : L.Perm L') :
    ∃ e : GradedPDData.Equiv (chowList L) (chowList L'), ∀ ℓ, IsAmple L ℓ → IsAmple L' (e ℓ) := by
  induction h with
  | nil => exact ⟨GradedPDData.Equiv.refl _, fun ℓ h => h⟩
  | cons N _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨GradedPDData.Equiv.tensorCongr (GradedPDData.Equiv.refl (chowData N)) e, ?_⟩
    intro ℓ hℓ
    obtain ⟨c, ℓ', hc, hℓ', rfl⟩ := hℓ.cons_inv
    convert IsAmple.cons hc (he ℓ' hℓ') using 1
    rw [map_add, GradedPDData.Equiv.tensorCongr_tmul, GradedPDData.Equiv.tensorCongr_tmul,
      ← GradedPDData.Equiv.coe_toAlgEquiv e 1, map_one]
    rfl
  | swap N₂ N₁ L => exact ⟨chowListSwapEquiv N₁ N₂ L, fun ℓ h => h.chowListSwap⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun ℓ h => he₂ _ (he₁ ℓ h)⟩

/-- The dimension of `chowList L` is invariant under permutations of `L`. -/
theorem dim_chowList_of_perm {L L' : List (ChowFactor α)} (h : L.Perm L') :
    (chowList L).dim = (chowList L').dim :=
  (exists_equiv_of_perm h).choose.dim_eq

/-- **Permutation invariance of the Hodge–Riemann relations.** If `L'` is a permutation of `L`,
then `chowList L` satisfies `HR(ℓ)` for every ample class `ℓ` if and only if `chowList L'`
does. -/
theorem ampleHodgeRiemann_iff_of_perm {L L' : List (ChowFactor α)} (h : L.Perm L') :
    AmpleHodgeRiemann L ↔ AmpleHodgeRiemann L' := by
  suffices H : ∀ {L L' : List (ChowFactor α)}, L.Perm L' →
      AmpleHodgeRiemann L' → AmpleHodgeRiemann L from ⟨H h.symm, H h⟩
  intro L L' h hL' ℓ hℓ
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  exact (e.hodgeRiemann_iff ℓ).2 (hL' _ (he ℓ hℓ))

/-- **Permutation invariance of the hard Lefschetz property.** If `L'` is a permutation of `L`,
then `chowList L` satisfies `HL(ℓ)` for every ample class `ℓ` if and only if `chowList L'`
does. -/
theorem ampleHardLefschetz_iff_of_perm {L L' : List (ChowFactor α)} (h : L.Perm L') :
    AmpleHardLefschetz L ↔ AmpleHardLefschetz L' := by
  suffices H : ∀ {L L' : List (ChowFactor α)}, L.Perm L' →
      AmpleHardLefschetz L' → AmpleHardLefschetz L from ⟨H h.symm, H h⟩
  intro L L' h hL' ℓ hℓ
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  exact (e.hardLefschetz_iff ℓ).2 (hL' _ (he ℓ hℓ))

end MathlibExt.Combinatorics.Matroid.Chow
