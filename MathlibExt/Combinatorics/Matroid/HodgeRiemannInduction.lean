/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowTensor.Star
public import MathlibExt.Combinatorics.Matroid.ChowPoincareDuality
public import MathlibExt.RingTheory.PoincareDuality.ProjectiveBundle
public import MathlibExt.RingTheory.PoincareDuality.Deformation

/-!
# The Hodge–Riemann relations for tensor products of matroid Chow rings

This file proves that every tensor product `chowList L = A*(N₁) ⊗ ⋯ ⊗ A*(N_k)` of Chow rings of
matroids satisfies the Hodge–Riemann relations `HR(ℓ)` for every ample class `ℓ`
(`ampleHodgeRiemann_chowList`), following the proof of T. Braden, J. Huh, J. P. Matherne,
N. Proudfoot and B. Wang, *A semi-small decomposition of the Chow ring of a matroid*, Adv. Math.
409 (2022), arXiv:2002.03341, Theorem 1.3 (2), (3), in Section 4, run over the tensor products
of `MathlibExt.Combinatorics.Matroid.ChowTensor`. This is the main step of the proof of
K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Theorem 1.4.

The induction is on the dimension of `chowList L` and then on the total size of the ground sets.
In dimension `0` the relations are immediate. Otherwise the hard Lefschetz property for all ample
classes follows from the Hodge–Riemann relations in smaller dimension
(`ampleHardLefschetz_of_forall_dim_lt`), so by deformation it suffices to prove the Hodge–Riemann
relations for one class `ℓ(d) ⊗ 1 + 1 ⊗ ℓ_B` with `d` submodular (`hodgeRiemann_of_isSubmodular`).
After moving a factor `N` of rank at least `2` to the front, pick an element `i` of its ground
set and use the decomposition of `A*(N)` of BHMPW, Theorem 1.1, tensored with the remaining
factors:

* if `i` is not a coloop, `A(N) = θ_i(A(N ＼ i)) ⊕ ⨁_F x_{F ∪ i} θ_i(A(N ＼ i))`, and each summand
  is a smaller tensor product, possibly shifted by one degree with a sign
  (`ampleHodgeRiemann_cons_of_not_isColoop`);
* if `i` is a coloop, the first two summands `θ_i(A(N ＼ i)) ⊕ x_{E \ i} θ_i(A(N ＼ i))` are
  handled by the projective bundle argument of
  `MathlibExt.RingTheory.PoincareDuality.ProjectiveBundle`, for the class
  `(θ_i(ℓ(c')) + ε x_{E \ i}) ⊗ 1 + 1 ⊗ ℓ_B` with `ε > 0` small
  (`ampleHodgeRiemann_cons_of_isColoop`). BHMPW avoid this case by choosing a non-coloop and
  treating Boolean matroids separately.

## Main results

* `hodgeRiemann_chowList_of_dim_eq_zero`: the relations in dimension `0`.
* `hodgeRiemann_of_isSubmodular`: deformation from a submodular class to every ample class.
* `satisfiesHodgeRiemann_flatSummand`: the summands attached to the flats `F ∈ S_i`.
* `eventually_isSubmodular_add_indicator`: `S ↦ c'(S \ {i}) + ε [S = E \ {i}]` is submodular
  for small `ε > 0`.
* `ampleHodgeRiemann_cons_of_not_isColoop`, `ampleHodgeRiemann_cons_of_isColoop`: the two
  induction steps.
* `ampleHodgeRiemann_chowList`: the Hodge–Riemann relations for all ample classes of all tensor
  products.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matroid.Chow

open TensorProduct MathlibExt.RingTheory.PoincareDuality Filter Topology
open scoped _root_.Matroid

universe u

variable {α : Type u}

/-- **Poincaré duality for the Chow rings of all finite loopless matroids of positive rank on `α`.**
It is stated in the form `ChowPD α`.

Source: Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Theorem 6.19. -/
theorem chowPD : ChowPD α := fun N _ _ _ hs => isPoincareDualityAlgebra_chowRing N hs

/-! ### Dimension zero -/

/-- The degree `0` piece of `chowList L` is spanned by `1`. -/
theorem chowList_grading_zero_le (L : List (ChowFactor α)) :
    (chowList L).grading 0 ≤ Submodule.span ℝ {1} := by
  induction L with
  | nil =>
    intro x _
    rw [Submodule.mem_span_singleton]
    exact ⟨x.down, by ext; simp⟩
  | cons N L ih =>
    change tensorGrading (gradedPiece N.matroid) (chowList L).grading 0 ≤ _
    rw [tensorGrading_le_iff]
    intro p q a b hpq ha hb
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [gradedPiece_zero, Submodule.mem_span_singleton] at ha
    obtain ⟨s, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (ih hb)
    rw [Submodule.mem_span_singleton]
    refine ⟨s * t, ?_⟩
    change (s * t) • ((1 : ChowRing N.matroid) ⊗ₜ[ℝ] (1 : (chowList L).carrier)) = _
    rw [smul_tmul_smul]

/-- If `chowList L` has dimension `0`, its degree map takes the value `1` at `1`. -/
theorem deg_one_chowList_of_dim_eq_zero (L : List (ChowFactor α)) (h : (chowList L).dim = 0) :
    (chowList L).deg 1 = 1 := by
  induction L with
  | nil => rfl
  | cons N L ih =>
    have h' : N.rank = 0 ∧ (chowList L).dim = 0 := by
      change N.rank + (chowList L).dim = 0 at h
      omega
    change tensorDeg (chowDegree N.matroid N.eRank_eq) (chowList L).deg
      ((1 : ChowRing N.matroid) ⊗ₜ[ℝ] (1 : (chowList L).carrier)) = 1
    rw [tensorDeg_tmul, ih h'.2, mul_one]
    have : IsEmpty (Fin N.rank) := by rw [h'.1]; infer_instance
    have := chowDegree_flag N.matroid N.eRank_eq (fun k => isEmptyElim k)
      (fun a => isEmptyElim a)
    rwa [Fintype.prod_empty] at this

/-- **The Hodge–Riemann relations in dimension zero.** If `chowList L` has dimension `0`, it
satisfies `HR(ℓ)` for every `ℓ`. -/
theorem hodgeRiemann_chowList_of_dim_eq_zero (L : List (ChowFactor α))
    (h : (chowList L).dim = 0) (ℓ : (chowList L).carrier) :
    HodgeRiemann (chowList L).grading (chowList L).dim (chowList L).deg ℓ := by
  intro q hq a ha ha0 _
  obtain rfl : q = 0 := by omega
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (chowList_grading_zero_le L ha)
  have hs : s ≠ 0 := by
    rintro rfl
    exact ha0 (zero_smul _ _)
  rw [h, Nat.zero_sub, pow_zero, one_mul, pow_zero, one_mul, smul_mul_smul_comm, mul_one,
    map_smul, deg_one_chowList_of_dim_eq_zero L h, smul_eq_mul, mul_one]
  exact mul_self_pos.2 hs

/-! ### Deformation along submodular classes -/

/-- Let `N` be a factor (`ChowFactor α`), `L` a list of factors, $d$ a real function on sets
(`d : Set α → ℝ`) and $\ell_B$ (`ℓB`) an element of the degree one piece
`(chowList L).grading 1` of `chowList L`. Then $\ell(d) \otimes 1 + 1 \otimes \ell_B$, where
$\ell(d)$ is `ellClass N.matroid d`, lies in the degree one piece of `chowList (N :: L)`. -/
theorem ellClass_tmul_add_mem_grading_one (N : ChowFactor α) (L : List (ChowFactor α))
    (d : Set α → ℝ) {ℓB : (chowList L).carrier} (hℓB : ℓB ∈ (chowList L).grading 1) :
    (ellClass N.matroid d ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB : (chowList (N :: L)).carrier) ∈
      (chowList (N :: L)).grading 1 := by
  have h₁ : ellClass N.matroid d ⊗ₜ[ℝ] (1 : (chowList L).carrier) ∈
      tensorGrading (gradedPiece N.matroid) (chowList L).grading (1 + 0) :=
    tmul_mem_tensorGrading (ellClass_mem_gradedPiece_one N.matroid d)
      (one_mem_chowList_grading_zero L)
  have h₂ : (1 : ChowRing N.matroid) ⊗ₜ[ℝ] ℓB ∈
      tensorGrading (gradedPiece N.matroid) (chowList L).grading (0 + 1) :=
    tmul_mem_tensorGrading (one_mem_gradedPiece_zero N.matroid) hℓB
  exact add_mem h₁ h₂

/-- **Deformation to an ample class.** Let `N` be a factor (`ChowFactor α`) with matroid $M$
(`N.matroid`) and `L` a list of factors, and suppose `chowList (N :: L)` satisfies the hard
Lefschetz property for all its ample classes (`AmpleHardLefschetz (N :: L)`). Let $\ell_B$ (`ℓB`)
be an ample class of `chowList L` (`IsAmple L ℓB`), $d$ a submodular function for $M$
(`IsSubmodular N.matroid d`) and $c$ a strictly submodular function for $M$
(`IsStrictlySubmodular N.matroid c`). If `chowList (N :: L)` satisfies the Hodge–Riemann
relations (`HodgeRiemann`, for its grading, dimension and degree map) for
$\ell(d) \otimes 1 + 1 \otimes \ell_B$, then it satisfies them for
$\ell(c) \otimes 1 + 1 \otimes \ell_B$, where $\ell(\cdot)$ is `ellClass N.matroid`.

Source: BHMPW, arXiv:2002.03341, proof of Theorem 1.3 (2), (3) in Section 4 (the Hodge–Riemann
relations for some convex class give them for every strictly convex class). -/
theorem hodgeRiemann_of_isSubmodular (N : ChowFactor α) (L : List (ChowFactor α))
    (hHL : AmpleHardLefschetz (N :: L)) {d c : Set α → ℝ} (hd : IsSubmodular N.matroid d)
    (hc : IsStrictlySubmodular N.matroid c) {ℓB : (chowList L).carrier} (hℓB : IsAmple L ℓB)
    (h : HodgeRiemann (chowList (N :: L)).grading (chowList (N :: L)).dim
      (chowList (N :: L)).deg (ellClass N.matroid d ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB)) :
    HodgeRiemann (chowList (N :: L)).grading (chowList (N :: L)).dim (chowList (N :: L)).deg
      (ellClass N.matroid c ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) := by
  have hA := isPD_chowList chowPD (N :: L)
  have hmem := fun e => ellClass_tmul_add_mem_grading_one N L e hℓB.mem_grading_one
  refine hA.hodgeRiemann_of_segment (hmem d) (hmem c) (fun t ht => ?_) h
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact hA.hardLefschetz_of_hodgeRiemann (hmem d) h
  · have heq : ((1 - t) • (ellClass N.matroid d ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) +
        t • (ellClass N.matroid c ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) : (chowList (N :: L)).carrier) =
        ellClass N.matroid (t • c + (1 - t) • d) ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB := by
      rw [ellClass_add, ellClass_smul, ellClass_smul, add_tmul, ← smul_tmul', ← smul_tmul']
      module
    rw [heq]
    exact hHL _ (IsAmple.cons (hc.smul_add_one_sub_smul hd hpos ht.2) hℓB)

/-! ### The summands attached to the flats `F ∈ S_i` -/

/-- **The summands $x_{F \cup \{i\}}\,\theta_i(A(M \setminus \{i\})) \otimes$ `chowList L`.**
Let `N` be a factor (`ChowFactor α`) with matroid $M$ (`N.matroid`) and $r$ = `N.rank`, $i$ an
element of `α`, $A(\cdot)$ the Chow ring (`ChowRing`) with degree $q$ piece $A^q(\cdot)$
(`gradedPiece`), $\theta_i : A(M \setminus \{i\}) \to A(M)$ the deletion pullback
(`deletionPullback N.matroid i`), and `L` a list of factors such that every list `L'` of factors
for which `chowList L'` has smaller dimension than `chowList (N :: L)` satisfies the Hodge–Riemann
relations for its ample classes (`AmpleHodgeRiemann L'`). Let $F$ be a nonempty proper flat of
$M \setminus \{i\}$ such that $F$ and $F \cup \{i\}$ are flats of $M$
(`F : deletionFlats N.matroid i`), $c'$ a strictly submodular function for $M \setminus \{i\}$,
and $\ell \in A(M)$ with $\ell\,y = \theta_i(\ell(c'))\,y$ for every $y$ in the image of
`flatSummandEmbedding F`, where $\ell(c')$ is `ellClass (N.matroid ＼ {i}) c'`. Then for every
ample class $\ell_B$ (`ℓB`) of `chowList L`, of dimension $s$ = `(chowList L).dim`, the graded
family `tensorGrading (flatSummand F) (chowList L).grading`, built from the grading of
`chowList L` and the family $q \mapsto x_{F \cup \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\}))$
(`flatSummand F`; $0$ for $q = 0$; $x_{F \cup \{i\}}$ is `xOf N.matroid (insert i F.1.1)`),
satisfies the Hodge–Riemann relations (`SatisfiesHodgeRiemann`) for
$\ell \otimes 1 + 1 \otimes \ell_B$ in dimension $r + s$ with the degree map
`tensorDeg (chowDegree N.matroid N.eRank_eq) (chowList L).deg`.

Source: BHMPW, arXiv:2002.03341, proof of Theorem 1.3 (2), (3) in Section 4, statement (v). -/
theorem satisfiesHodgeRiemann_flatSummand (N : ChowFactor α) (L : List (ChowFactor α))
    (ih : ∀ L' : List (ChowFactor α), (chowList L').dim < (chowList (N :: L)).dim →
      AmpleHodgeRiemann L')
    {i : α} (F : deletionFlats N.matroid i) {c' : Set α → ℝ}
    (hc' : IsStrictlySubmodular (N.matroid ＼ {i}) c') {ℓ : ChowRing N.matroid}
    (hℓ : ∀ u, ℓ * flatSummandEmbedding F u =
      deletionPullback N.matroid i (ellClass (N.matroid ＼ {i}) c') * flatSummandEmbedding F u)
    {ℓB : (chowList L).carrier} (hℓB : IsAmple L ℓB) :
    SatisfiesHodgeRiemann (N.rank + (chowList L).dim)
      (tensorDeg (chowDegree N.matroid N.eRank_eq) (chowList L).deg)
      (ℓ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) (tensorGrading (flatSummand F) (chowList L).grading) := by
  classical
  obtain ⟨j, hj⟩ := (insertFlat F).sdiff_nonempty N.matroid
  obtain ⟨i', hi'⟩ := F.1.2.2.1
  let C : ChowFactor α := ChowFactor.ofNonempty (N.matroid ／ (insertFlat F).1)
    ((insertFlat F).sdiff_nonempty N.matroid)
  let R : ChowFactor α := ChowFactor.ofNonempty (N.matroid ↾ F.1.1) F.1.2.2.1
  have hrank : N.rank = C.rank + R.rank + 2 :=
    rank_eq_of_insertFlat F N.eRank_eq C.eRank_eq R.eRank_eq
  have hc₁ := isStrictlySubmodular_contract_insertFlat F hc' hj
  have hc₂ := isStrictlySubmodular_restrict_deletionFlat F hc' hi'
  have hT := (isPD_chowData chowPD C).tensor (isPD_chowData chowPD R)
  have hℓ₀ : (ellClass C.matroid (fun K => c' (K ∪ F.1.1) - c' F.1.1 * if j ∈ K then 0 else 1)
      ⊗ₜ[ℝ] (1 : ChowRing R.matroid) + (1 : ChowRing C.matroid) ⊗ₜ[ℝ]
        ellClass R.matroid (fun K => c' K - c' F.1.1 * if i' ∈ K then 1 else 0)) ∈
      ((chowData C).tensor (chowData R)).grading 1 := by
    have h₁ : ellClass C.matroid (fun K => c' (K ∪ F.1.1) - c' F.1.1 * if j ∈ K then 0 else 1)
        ⊗ₜ[ℝ] (1 : ChowRing R.matroid) ∈
        tensorGrading (gradedPiece C.matroid) (gradedPiece R.matroid) (1 + 0) :=
      tmul_mem_tensorGrading (ellClass_mem_gradedPiece_one _ _) (one_mem_gradedPiece_zero _)
    have h₂ : (1 : ChowRing C.matroid) ⊗ₜ[ℝ]
        ellClass R.matroid (fun K => c' K - c' F.1.1 * if i' ∈ K then 1 else 0) ∈
        tensorGrading (gradedPiece C.matroid) (gradedPiece R.matroid) (0 + 1) :=
      tmul_mem_tensorGrading (one_mem_gradedPiece_zero _) (ellClass_mem_gradedPiece_one _ _)
    exact add_mem h₁ h₂
  rw [satisfiesHodgeRiemann_tensorGrading_map_iff (isPD_chowData chowPD N)
    (isPD_chowList chowPD L) hT hℓ₀ hℓB.mem_grading_one (c := 1) (by omega) (-1) (by norm_num)
    (flatSummandEmbedding F) (fun a => ?he) (fun p q _ a _ b _ => ?hdeg)
    (fun q => (flatSummandEmbedding_injective F).injOn)
    (fun q => (map_flatSummandEmbedding_tensorGrading F q).symm)
    (fun q hq => by obtain rfl : q = 0 := (by omega); exact flatSummand_zero F)
    (flatSummand_le_gradedPiece F)]
  case he =>
    rw [hℓ, deletionPullback_ellClass_mul_flatSummandEmbedding F hc'.1 hc'.2.1 hj hi']
  case hdeg =>
    rw [chowDegree_flatSummandEmbedding_mul F N.eRank_eq C.eRank_eq R.eRank_eq]
    ring
  have key := ih (C :: R :: L) (by
      change C.rank + (R.rank + (chowList L).dim) < N.rank + (chowList L).dim
      omega) _ (IsAmple.cons hc₁ (IsAmple.cons hc₂ hℓB))
  refine ((GradedPDData.Equiv.tensorAssoc (chowData C) (chowData R) (chowList L)).hodgeRiemann_iff
    _).2 ?_
  convert key using 1
  rw [show (1 : ((chowData C).tensor (chowData R)).carrier) =
      ((1 : ChowRing C.matroid) ⊗ₜ[ℝ] (1 : ChowRing R.matroid) :
        ChowRing C.matroid ⊗[ℝ] ChowRing R.matroid) from rfl,
    show (1 : (chowList (R :: L)).carrier) =
      ((1 : ChowRing R.matroid) ⊗ₜ[ℝ] (1 : (chowList L).carrier) :
        ChowRing R.matroid ⊗[ℝ] (chowList L).carrier) from rfl,
    add_tmul, map_add, map_add, GradedPDData.Equiv.tensorAssoc_tmul,
    GradedPDData.Equiv.tensorAssoc_tmul, GradedPDData.Equiv.tensorAssoc_tmul, tmul_add]
  abel

/-! ### The step for an element that is not a coloop -/

/-- **The induction step at a non-coloop.** Let `N` be a factor (`ChowFactor α`) with matroid $M$
(`N.matroid`), ground set $E$ (`N.matroid.E`) and $r$ = `N.rank`, $i \in E$ not a coloop of $M$ with
$E \setminus \{i\}$ nonempty, and `L` a list of factors. Suppose every list `L'` of factors for
which `chowList L'` has smaller dimension than `chowList (N :: L)` satisfies the Hodge–Riemann
relations for its ample classes (`AmpleHodgeRiemann L'`), and that, whenever $M \setminus \{i\}$ has
rank $r + 1$, the same holds for the list whose first factor is $M \setminus \{i\}$ (with `rank`
$r$) followed by `L`. Then the list obtained by prepending `N` to `L` (`N :: L`) satisfies the
Hodge–Riemann relations for its ample classes (`AmpleHodgeRiemann (N :: L)`).

Source: BHMPW, arXiv:2002.03341, Theorem 1.1 (the decomposition used in the proof) and the proof of
Theorem 1.3 (2), (3) in Section 4. -/
theorem ampleHodgeRiemann_cons_of_not_isColoop (N : ChowFactor α) (L : List (ChowFactor α))
    (ih : ∀ L' : List (ChowFactor α), (chowList L').dim < (chowList (N :: L)).dim →
      AmpleHodgeRiemann L')
    {i : α} (hi : i ∈ N.matroid.E) (hic : ¬ N.matroid.IsColoop i)
    (hne : (N.matroid.E \ {i}).Nonempty)
    (hdel : ∀ hr' : (N.matroid ＼ {i}).eRank = N.rank + 1,
      AmpleHodgeRiemann (⟨N.matroid ＼ {i}, N.rank, hr'⟩ :: L)) :
    AmpleHodgeRiemann (N :: L) := by
  classical
  have hHL := ampleHardLefschetz_of_forall_dim_lt chowPD (N :: L) ih
  have := Fintype.ofFinite (deletionFlats N.matroid i)
  have hr' : (N.matroid ＼ {i}).eRank = N.rank + 1 :=
    (_root_.Matroid.not_isColoop_iff_eRank_deleteElem_eq.mp hic).trans N.eRank_eq
  let N' : ChowFactor α := ⟨N.matroid ＼ {i}, N.rank, hr'⟩
  intro ℓ hℓ
  obtain ⟨c, ℓB, hc, hℓB, rfl⟩ := hℓ.cons_inv
  obtain ⟨c', hc'⟩ : ∃ c' : Set α → ℝ, IsStrictlySubmodular (N.matroid ＼ {i}) c' :=
    ⟨_, isStrictlySubmodular_ncard_mul_ncard_diff _⟩
  refine hodgeRiemann_of_isSubmodular N L hHL hc'.comp_diff hc hℓB ?_
  rw [← deletionPullback_ellClass i c' hc'.1 hc'.2.1]
  have hθ : deletionPullback N.matroid i (ellClass (N.matroid ＼ {i}) c') ∈
      deletionSummand N.matroid i 1 :=
    mem_deletionSummand.2 ⟨_, ellClass_mem_gradedPiece_one _ _, rfl⟩
  refine hodgeRiemann_tensorGrading_of_decomposition (isPD_chowData chowPD N)
    (isPD_chowList chowPD L) (deletionSummand_le_gradedPiece 1 hθ) hℓB.mem_grading_one
    (Finset.univ : Finset (Option (deletionFlats N.matroid i)))
    (fun k q => deletionDecomposition q k) (fun q => ?_)
    (fun k _ k' _ hkk' p p' _ x hx y hy =>
      chowDegree_deletionDecomposition_mul N.eRank_eq hkk' hx hy)
    (fun k _ q x hx => ?_) (fun k _ => ?_)
  · simp only [Finset.mem_univ, iSup_true]
    exact iSup_deletionDecomposition hi hic q
  · rcases k with _ | F
    · exact add_comm 1 q ▸ mul_mem_deletionSummand hθ hx
    · exact add_comm 1 q ▸ mul_mem_flatSummand F hθ hx
  · rcases k with _ | F
    · rw [satisfiesHodgeRiemann_tensorGrading_map_iff (isPD_chowData chowPD N)
        (isPD_chowList chowPD L) (isPD_chowData chowPD N') (ellClass_mem_gradedPiece_one _ _)
        hℓB.mem_grading_one (c := 0) rfl 1 (by simp)
        (deletionPullback N.matroid i).toLinearMap
        (fun a => map_mul (deletionPullback N.matroid i) _ _)
        (fun p q _ a _ b _ => ?_) (fun q => (deletionPullback_injective hne).injOn)
        (fun q => rfl) (fun q hq => absurd hq (Nat.not_lt_zero q))
        (fun q => deletionDecomposition_le_gradedPiece q none)]
      · exact hdel hr' _ (IsAmple.cons hc' hℓB)
      · rw [one_mul]
        exact chowDegree_deletionPullback_mul_of_not_isColoop hic N.eRank_eq hr' a b
    · exact satisfiesHodgeRiemann_flatSummand N L ih F hc' (fun u => rfl) hℓB

/-! ### The step for a coloop -/

/-- Let $M$ be a finite matroid (`[M.Finite]`) with ground set $E$ (`M.E`), $i$ an element of `α`,
$A^q(\cdot)$ the degree $q$ piece of the Chow ring (`gradedPiece`),
$\theta_i : A(M \setminus \{i\}) \to A(M)$ the deletion pullback (`deletionPullback M i`) and
$x_{E \setminus \{i\}}$ the class `xOf M (M.E \ {i})` (the generator of $E \setminus \{i\}$ when it
is a nonempty proper flat of $M$, and $0$ otherwise). Let $S$ be a commutative $\mathbb{R}$-algebra,
`B` a family of subspaces of $S$ indexed by $\mathbb{N}$, $T$ the family
`tensorGrading (gradedPiece (M ＼ {i})) B`, $\Theta = \theta_i \otimes \mathrm{id}_S$ and
$t = x_{E \setminus \{i\}} \otimes 1$. Then for every $n$, the subspace
$\Theta(T^n) + t\,\Theta(T^{n-1})$ (`ProjectiveBundle.subspace`, with $T^{n-1}$ read as $0$ for
$n = 0$) is the degree $n$ piece of the tensor grading (`tensorGrading`) of the family
$U^q = \theta_i(A^q(M \setminus \{i\})) + x_{E \setminus \{i\}}\theta_i(A^{q-1}(M \setminus \{i\}))$
(the supremum of `deletionSummand M i q` and `coloopSummand M i q`, the second term $0$ for $q = 0$)
with `B`. -/
theorem subspace_deletionPullback_eq_tensorGrading {M : _root_.Matroid α} [M.Finite] (i : α)
    {S : Type*} [CommRing S] [Algebra ℝ S] (B : ℕ → Submodule ℝ S) (n : ℕ) :
    ProjectiveBundle.subspace (Algebra.TensorProduct.map (deletionPullback M i) (AlgHom.id ℝ S))
        (xOf M (M.E \ {i}) ⊗ₜ[ℝ] (1 : S)) (tensorGrading (gradedPiece (M ＼ {i})) B) n =
      tensorGrading (fun q => deletionSummand M i q ⊔ coloopSummand M i q) B n := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, tensorGrading_le_iff]
      intro p q a b hpq ha hb
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      exact hpq ▸ tmul_mem_tensorGrading (Submodule.mem_sup_left ⟨a, ha, rfl⟩) hb
    · rcases n with _ | n
      · rw [ProjectiveBundle.gradingShift_zero, Submodule.map_bot]
        exact bot_le
      · rw [ProjectiveBundle.gradingShift_succ, Submodule.map_le_iff_le_comap,
          tensorGrading_le_iff]
        intro p q a b hpq ha hb
        rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.mulLeft_apply,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have h : xOf M (M.E \ {i}) * deletionPullback M i a ∈ coloopSummand M i (p + 1) :=
          mem_coloopSummand_succ.2 ⟨a, ha, rfl⟩
        rw [show n + 1 = p + 1 + q by omega]
        exact tmul_mem_tensorGrading (Submodule.mem_sup_right h) hb
  · rw [tensorGrading_le_iff]
    intro p q a b hpq ha hb
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
    rw [add_tmul]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · obtain ⟨a', ha', rfl⟩ := hy
      exact ⟨a' ⊗ₜ[ℝ] b, hpq ▸ tmul_mem_tensorGrading ha' hb, by
        rw [AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl⟩
    · rcases p with _ | p
      · rw [coloopSummand_zero, Submodule.mem_bot] at hz
        rw [hz, zero_tmul]
        exact zero_mem _
      · obtain ⟨a', ha', rfl⟩ := mem_coloopSummand_succ.1 hz
        subst hpq
        rw [show p + 1 + q = p + q + 1 by omega, ProjectiveBundle.gradingShift_succ]
        refine ⟨a' ⊗ₜ[ℝ] b, tmul_mem_tensorGrading ha' hb, ?_⟩
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Let $M$ be a finite loopless matroid (`[M.Finite]`, `[M.Loopless]`) with ground set $E$
(`M.E`), $i$ an element of `α`, and $F$ a nonempty proper flat of $M \setminus \{i\}$ such that $F$
and $F \cup \{i\}$ are flats of $M$ (`F : deletionFlats M i`). Then $x_{E \setminus \{i\}}$
(`xOf M (M.E \ {i})`: the generator of $E \setminus \{i\}$ when it is a nonempty proper flat of
$M$, and $0$ otherwise) annihilates the image of `flatSummandEmbedding F`. -/
theorem xOf_ground_diff_mul_flatSummandEmbedding {M : _root_.Matroid α} [M.Finite] [M.Loopless]
    {i : α} (F : deletionFlats M i)
    (u : ChowRing (M ／ (insertFlat F).1) ⊗[ℝ] ChowRing (M ↾ F.1.1)) :
    xOf M (M.E \ {i}) * flatSummandEmbedding F u = 0 := by
  obtain ⟨r₁, hr₁⟩ := exists_eRank_eq_add_one (M ／ (insertFlat F).1)
    ((insertFlat F).sdiff_nonempty M)
  obtain ⟨rF, hrF⟩ := exists_eRank_eq_add_one (M ↾ F.1.1) F.1.2.2.1
  have hT := (isPoincareDualityAlgebra_chowRing _ hr₁).tensorProduct
    (isPoincareDualityAlgebra_chowRing _ hrF)
  have hu : u ∈ ⨆ q, tensorGrading (gradedPiece (M ／ (insertFlat F).1))
      (gradedPiece (M ↾ F.1.1)) q := by
    rw [hT.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  have hx : xOf M (M.E \ {i}) ∈ coloopSummand M i 1 :=
    mem_coloopSummand_succ.2 ⟨1, one_mem_gradedPiece_zero _, by rw [map_one, mul_one]⟩
  refine Submodule.iSup_induction _
    (motive := fun u => xOf M (M.E \ {i}) * flatSummandEmbedding F u = 0)
    hu (fun q u hu => ?_) (by rw [map_zero, mul_zero]) (fun u v hu hv => ?_)
  · have hv : flatSummandEmbedding F u ∈ flatSummand F (q + 1) := by
      rw [← map_flatSummandEmbedding_tensorGrading F q]
      exact ⟨u, hu, rfl⟩
    exact coloopSummand_mul_flatSummand F hx hv
  · rw [map_add, mul_add, hu, hv, add_zero]

/-- Let $M$ be a finite matroid (`[M.Finite]`) with ground set $E$ (`M.E`), $i$ a coloop of $M$ with
$E \setminus \{i\}$ nonempty, $A^q(\cdot)$ the degree $q$ piece of the Chow ring (`gradedPiece`),
$\theta_i : A(M \setminus \{i\}) \to A(M)$ the deletion pullback (`deletionPullback M i`) and
$x_{E \setminus \{i\}}$ the class `xOf M (M.E \ {i})`. For
$\ell \in \theta_i(A^1(M \setminus \{i\}))$ and $\varepsilon \in \mathbb{R}$, multiplication by
$\ell + \varepsilon\,x_{E \setminus \{i\}}$ maps
$\theta_i(A^q(M \setminus \{i\})) + x_{E \setminus \{i\}}\,\theta_i(A^{q-1}(M \setminus \{i\}))$
(the supremum of `deletionSummand M i q` and `coloopSummand M i q`, the second term $0$ for $q = 0$)
into the same family in degree $q + 1$, for every $q$. -/
theorem mul_mem_deletionSummand_sup_coloopSummand {M : _root_.Matroid α} [M.Finite] {i : α}
    (hic : M.IsColoop i) {j : α} (hj : j ∈ M.E \ {i}) {ℓ : ChowRing M}
    (hℓ : ℓ ∈ deletionSummand M i 1) (ε : ℝ) {q : ℕ} {x : ChowRing M}
    (hx : x ∈ deletionSummand M i q ⊔ coloopSummand M i q) :
    (ℓ + ε • xOf M (M.E \ {i})) * x ∈ deletionSummand M i (q + 1) ⊔ coloopSummand M i (q + 1) := by
  classical
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have hxy : xOf M (M.E \ {i}) * y ∈ coloopSummand M i (q + 1) := by
    obtain ⟨a, ha, rfl⟩ := mem_deletionSummand.1 hy
    exact mem_coloopSummand_succ.2 ⟨a, ha, rfl⟩
  have hxz : xOf M (M.E \ {i}) * z ∈ coloopSummand M i (q + 1) := by
    rcases q with _ | q
    · rw [coloopSummand_zero, Submodule.mem_bot] at hz
      rw [hz, mul_zero]
      exact zero_mem _
    · obtain ⟨a, ha, rfl⟩ := mem_coloopSummand_succ.1 hz
      have hγ : alphaClass (M ＼ {i}) j ∈ gradedPiece (M ＼ {i}) 1 := by
        rw [alphaClass_eq_ellClass_indicator]
        exact ellClass_mem_gradedPiece_one _ _
      refine mem_coloopSummand_succ.2 ⟨-(alphaClass (M ＼ {i}) j * a), ?_, ?_⟩
      · exact neg_mem (add_comm 1 q ▸ mul_mem_gradedPiece _ hγ ha)
      · rw [map_neg, map_mul, ← mul_assoc (xOf M (M.E \ {i})) (xOf M (M.E \ {i})),
          xOf_ground_diff_mul_self i hic hj]
        ring
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc]
  refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
    (Submodule.mem_sup_right (add_mem (Submodule.smul_mem _ _ hxy) (Submodule.smul_mem _ _ hxz)))
  · exact add_comm 1 q ▸ mul_mem_deletionSummand hℓ hy
  · exact add_comm 1 q ▸ mul_mem_coloopSummand hℓ hz

/-- **A small perturbation stays submodular.** Let $M$ be a finite matroid (`[M.Finite]`) with
ground set $E$ (`M.E`), $i \in E$ with $E \setminus \{i\}$ nonempty, and $c'$ a strictly submodular
function for $M \setminus \{i\}$ (`IsStrictlySubmodular (M ＼ {i}) c'`). For all sufficiently small
$\varepsilon > 0$, the function
$S \mapsto c'(S \setminus \{i\}) + \varepsilon\,[S = E \setminus \{i\}]$, where
$[S = E \setminus \{i\}]$ is $1$ if $S = E \setminus \{i\}$ and $0$ otherwise, is submodular for
$M$ (`IsSubmodular M`). -/
theorem eventually_isSubmodular_add_indicator {M : _root_.Matroid α} [M.Finite] {i : α}
    (hi : i ∈ M.E) (hne : (M.E \ {i}).Nonempty) {c' : Set α → ℝ}
    (hc' : IsStrictlySubmodular (M ＼ {i}) c') [∀ S : Set α, Decidable (S = M.E \ {i})] :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsSubmodular M (fun S => c' (S \ {i}) + ε * if S = M.E \ {i} then 1 else 0) := by
  have hHfin : (M.E \ {i}).Finite := M.ground_finite.subset Set.sdiff_subset
  let P : Set (Set α × Set α) :=
    {p | p.1 ⊆ M.E \ {i} ∧ p.2 ⊆ M.E \ {i} ∧ ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1}
  have hP : P.Finite :=
    (hHfin.finite_subsets.prod hHfin.finite_subsets).subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hmargin : ∀ p ∈ P, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε < c' p.1 + c' p.2 - c' (p.1 ∩ p.2) - c' (p.1 ∪ p.2) := by
    intro p hp
    have := hc'.2.2 p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  filter_upwards [(hP.eventually_all).2 hmargin, self_mem_nhdsWithin] with ε hε hε0
  have hε0' : (0 : ℝ) < ε := hε0
  have hiH : i ∉ M.E \ {i} := fun h => h.2 rfl
  have hbase := hc'.comp_diff
  refine ⟨?_, ?_, fun I₁ I₂ h₁ h₂ => ?_⟩
  · simp only [Set.empty_sdiff, hc'.1, zero_add]
    rw [ite_eq_right hne.ne_empty.symm, mul_zero]
  · have : M.E ≠ M.E \ {i} := fun h => hiH (h ▸ hi)
    beta_reduce
    rw [ite_eq_right this, mul_zero, add_zero]
    exact hc'.2.1
  · have hb := hbase.2.2 I₁ I₂ h₁ h₂
    simp only at hb ⊢
    by_cases hU : I₁ ∪ I₂ = M.E \ {i}
    · by_cases hu : I₁ = M.E \ {i}
      · have h2 : I₂ ⊆ I₁ := hu ▸ hU ▸ Set.subset_union_right
        rw [Set.inter_eq_right.2 h2] at hb ⊢
        rw [ite_eq_left hU, ite_eq_left hu]
        linarith
      by_cases hv : I₂ = M.E \ {i}
      · have h1 : I₁ ⊆ I₂ := hv ▸ hU ▸ Set.subset_union_left
        rw [Set.inter_eq_left.2 h1] at hb ⊢
        rw [ite_eq_left hU, ite_eq_left hv]
        linarith
      have h1H : I₁ ⊆ M.E \ {i} := hU ▸ Set.subset_union_left
      have h2H : I₂ ⊆ M.E \ {i} := hU ▸ Set.subset_union_right
      have hI : I₁ ∩ I₂ ≠ M.E \ {i} := fun h =>
        hu (Set.Subset.antisymm h1H (h ▸ Set.inter_subset_left))
      have h12 : ¬ I₁ ⊆ I₂ := fun h => hv (by rw [← hU, Set.union_eq_right.2 h])
      have h21 : ¬ I₂ ⊆ I₁ := fun h => hu (by rw [← hU, Set.union_eq_left.2 h])
      have hm := hε (I₁, I₂) ⟨h1H, h2H, h12, h21⟩
      have e₁ : I₁ \ {i} = I₁ := Set.sdiff_singleton_eq_self fun h => hiH (h1H h)
      have e₂ : I₂ \ {i} = I₂ := Set.sdiff_singleton_eq_self fun h => hiH (h2H h)
      have e₃ : (I₁ ∩ I₂) \ {i} = I₁ ∩ I₂ :=
        Set.sdiff_singleton_eq_self fun h => hiH (h1H h.1)
      have e₄ : (I₁ ∪ I₂) \ {i} = I₁ ∪ I₂ :=
        Set.sdiff_singleton_eq_self fun h => hiH (hU ▸ h)
      rw [e₁, e₂, e₃, e₄, ite_eq_left hU, ite_eq_right hu, ite_eq_right hv, ite_eq_right hI]
      simp only at hm
      linarith
    · rw [ite_eq_right hU]
      by_cases hI : I₁ ∩ I₂ = M.E \ {i}
      · have hcase : I₁ = M.E \ {i} ∨ I₂ = M.E \ {i} := by
          by_cases hi₁ : i ∈ I₁
          · have hi₂ : i ∉ I₂ := fun h => hiH (hI ▸ ⟨hi₁, h⟩)
            exact Or.inr (Set.Subset.antisymm (Set.subset_sdiff_singleton h₂ hi₂)
              (hI ▸ Set.inter_subset_right))
          · exact Or.inl (Set.Subset.antisymm (Set.subset_sdiff_singleton h₁ hi₁)
              (hI ▸ Set.inter_subset_left))
        rw [ite_eq_left hI]
        rcases hcase with h | h
        · rw [ite_eq_left h]
          split_ifs <;> linarith
        · rw [ite_eq_left h]
          split_ifs <;> linarith
      · rw [ite_eq_right hI]
        split_ifs <;> linarith

/-- For a coloop `i` with `E \ {i}` nonempty, `ℓ(S ↦ [S = E \ {i}]) = x_{E \ i}`. -/
theorem ellClass_indicator_ground_diff {M : _root_.Matroid α} [M.Finite] {i : α}
    (hic : M.IsColoop i) (hne : (M.E \ {i}).Nonempty) [∀ S : Set α, Decidable (S = M.E \ {i})] :
    ellClass M (fun S => if S = M.E \ {i} then 1 else 0) = xOf M (M.E \ {i}) := by
  have := Fintype.ofFinite (ProperFlat M)
  let H : ProperFlat M := ⟨M.E \ {i}, hic.isFlat_ground_sdiff, hne, fun h => by
    have hi := hic.mem_ground
    rw [← h] at hi
    exact hi.2 rfl⟩
  rw [ellClass_eq_sum, Finset.sum_eq_single H
    (fun F _ hF => by rw [ite_eq_right (fun h => hF (Subtype.ext h)), zero_smul])
    (fun h => absurd (Finset.mem_univ H) h), ite_eq_left rfl, one_smul]
  exact (xOf_val H).symm

/-- **The induction step at a coloop.** Let `N` be a factor (`ChowFactor α`) with matroid $M$
(`N.matroid`) and ground set $E$ (`N.matroid.E`), $i$ a coloop of $M$ with $E \setminus \{i\}$
nonempty, and `L` a list of factors such that every list `L'` of factors for which `chowList L'` has
smaller dimension than `chowList (N :: L)` satisfies the Hodge–Riemann relations for its ample
classes (`AmpleHodgeRiemann L'`). Then the list obtained by prepending `N` to `L` (`N :: L`)
satisfies the Hodge–Riemann relations for its ample classes (`AmpleHodgeRiemann (N :: L)`).

Source: BHMPW, arXiv:2002.03341, Theorem 1.1 (the decomposition used in the proof). -/
theorem ampleHodgeRiemann_cons_of_isColoop (N : ChowFactor α) (L : List (ChowFactor α))
    (ih : ∀ L' : List (ChowFactor α), (chowList L').dim < (chowList (N :: L)).dim →
      AmpleHodgeRiemann L')
    {i : α} (hic : N.matroid.IsColoop i) (hne : (N.matroid.E \ {i}).Nonempty) :
    AmpleHodgeRiemann (N :: L) := by
  classical
  have hHL := ampleHardLefschetz_of_forall_dim_lt chowPD (N :: L) ih
  have := Fintype.ofFinite (deletionFlats N.matroid i)
  obtain ⟨M, r, hr⟩ := N
  obtain ⟨r', hr'⟩ := exists_eRank_eq_add_one (M ＼ {i}) hne
  obtain rfl : r = r' + 1 := by
    have h := eRank_deleteElem_add_one_of_isColoop hic
    rw [hr', hr] at h
    have h' : ((r' + 1 + 1 : ℕ) : ℕ∞) = ((r + 1 : ℕ) : ℕ∞) := by
      push_cast
      exact h
    have := Nat.cast_injective h'
    omega
  let N' : ChowFactor α := ⟨M ＼ {i}, r', hr'⟩
  have hHR' := ih (N' :: L) (by
    change r' + (chowList L).dim < r' + 1 + (chowList L).dim
    omega)
  intro ℓ hℓ
  obtain ⟨c, ℓB, hc, hℓB, rfl⟩ := hℓ.cons_inv
  obtain ⟨c', hc'⟩ : ∃ c' : Set α → ℝ, IsStrictlySubmodular (M ＼ {i}) c' :=
    ⟨_, isStrictlySubmodular_ncard_mul_ncard_diff _⟩
  obtain ⟨j, hj⟩ := id hne
  have hi : i ∈ M.E := hic.mem_ground
  -- The projective bundle data on `A(M) ⊗ B` over `A(M ＼ i) ⊗ B`.
  have hS := isPD_chowList chowPD (N' :: L)
  have hA : IsPoincareDualityAlgebra (tensorGrading (gradedPiece M) (chowList L).grading)
      (r' + (chowList L).dim + 1) (tensorDeg (chowDegree M hr) (chowList L).deg) := by
    have h := isPD_chowList chowPD (⟨M, r' + 1, hr⟩ :: L)
    rwa [show r' + (chowList L).dim + 1 = r' + 1 + (chowList L).dim by omega]
  let θ' := Algebra.TensorProduct.map (deletionPullback M i) (AlgHom.id ℝ (chowList L).carrier)
  have hθA : ∀ q, ∀ a ∈ tensorGrading (gradedPiece (M ＼ {i})) (chowList L).grading q,
      θ' a ∈ tensorGrading (gradedPiece M) (chowList L).grading q := by
    intro q a ha
    refine tensorGrading_induction (P := fun a => θ' a ∈ _) (by rw [map_zero]; exact zero_mem _)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun t x hx => by rw [map_smul]; exact Submodule.smul_mem _ t hx)
      (fun p q a b hpq ha hb => ?_) ha
    simp only [θ', Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact hpq ▸ tmul_mem_tensorGrading (deletionPullback_mem_gradedPiece i ha) hb
  have hdeg : ∀ b, tensorDeg (chowDegree M hr) (chowList L).deg
      ((xOf M (M.E \ {i}) ⊗ₜ[ℝ] (1 : (chowList L).carrier)) * θ' b) =
      tensorDeg (chowDegree (M ＼ {i}) hr') (chowList L).deg b := by
    intro b
    induction b using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [θ', Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorDeg_tmul]
      have h := chowDegree_xOf_mul_deletionPullback_mul_of_isColoop hic hr hr' a 1
      rw [map_one, mul_one, mul_one] at h
      rw [h]
    | add x y hx hy =>
      rw [map_add, show ∀ a b c : ChowRing M ⊗[ℝ] (chowList L).carrier,
        a * (b + c) = a * b + a * c from fun a b c => Distrib.left_distrib a b c,
        map_add, map_add, hx, hy]
  have hℓS := ellClass_tmul_add_mem_grading_one N' L c' hℓB.mem_grading_one
  have hPB := ProjectiveBundle.eventually_satisfiesHodgeRiemann hS hℓS
    (hHR' _ (IsAmple.cons hc' hℓB)) hA hθA hdeg
  obtain ⟨ε, ⟨hPBε, hsub⟩, hε0⟩ :=
    ((hPB.and (eventually_isSubmodular_add_indicator hi hne hc')).and
      self_mem_nhdsWithin).exists
  refine hodgeRiemann_of_isSubmodular _ L hHL hsub hc hℓB ?_
  have hd : ellClass M (fun S => c' (S \ {i}) + ε * if S = M.E \ {i} then 1 else 0) =
      deletionPullback M i (ellClass (M ＼ {i}) c') + ε • xOf M (M.E \ {i}) := by
    rw [show (fun S => c' (S \ {i}) + ε * if S = M.E \ {i} then 1 else 0) =
        (fun S => c' (S \ {i})) + ε • (fun S => if S = M.E \ {i} then (1 : ℝ) else 0) from rfl,
      ellClass_add, ellClass_smul, deletionPullback_ellClass i c' hc'.1 hc'.2.1,
      ellClass_indicator_ground_diff hic hne]
  rw [hd]
  have hθ : deletionPullback M i (ellClass (M ＼ {i}) c') ∈ deletionSummand M i 1 :=
    mem_deletionSummand.2 ⟨_, ellClass_mem_gradedPiece_one _ _, rfl⟩
  have hxH : xOf M (M.E \ {i}) ∈ coloopSummand M i 1 :=
    mem_coloopSummand_succ.2 ⟨1, one_mem_gradedPiece_zero _, by rw [map_one, mul_one]⟩
  refine hodgeRiemann_tensorGrading_of_decomposition (isPD_chowData chowPD _)
    (isPD_chowList chowPD L)
    (add_mem (deletionSummand_le_gradedPiece 1 hθ)
      (Submodule.smul_mem _ ε (xOf_mem_gradedPiece_one _)))
    hℓB.mem_grading_one (Finset.univ : Finset (Option (deletionFlats M i)))
    (fun k q => coloopDecomposition q k) (fun q => ?_)
    (fun k _ k' _ hkk' p p' _ x hx y hy =>
      chowDegree_coloopDecomposition_mul hr hkk' hx hy)
    (fun k _ q x hx => ?_) (fun k _ => ?_)
  · simp only [Finset.mem_univ, iSup_true]
    exact iSup_coloopDecomposition hic q
  · rcases k with _ | F
    · exact mul_mem_deletionSummand_sup_coloopSummand hic hj hθ ε hx
    · change _ ∈ flatSummand F (q + 1)
      rw [add_mul, smul_mul_assoc, coloopSummand_mul_flatSummand F hxH hx, smul_zero, add_zero]
      exact add_comm 1 q ▸ mul_mem_flatSummand F hθ hx
  · rcases k with _ | F
    · have hV : tensorGrading (fun q => coloopDecomposition (M := M) (i := i) q none)
          (chowList L).grading =
          ProjectiveBundle.subspace θ' (xOf M (M.E \ {i}) ⊗ₜ[ℝ] (1 : (chowList L).carrier))
            (tensorGrading (gradedPiece (M ＼ {i})) (chowList L).grading) :=
        funext fun n => (subspace_deletionPullback_eq_tensorGrading i _ n).symm
      have hcls : θ' (ellClass (M ＼ {i}) c' ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] ℓB) +
          ε • (xOf M (M.E \ {i}) ⊗ₜ[ℝ] (1 : (chowList L).carrier)) =
          (deletionPullback M i (ellClass (M ＼ {i}) c') + ε • xOf M (M.E \ {i})) ⊗ₜ[ℝ] 1 +
            1 ⊗ₜ[ℝ] ℓB := by
        simp only [θ', map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
          add_tmul, smul_tmul']
        abel
      rw [hV, show r' + 1 + (chowList L).dim = r' + (chowList L).dim + 1 by omega, ← hcls]
      exact hPBε
    · exact satisfiesHodgeRiemann_flatSummand _ L ih F hc' (fun u => by
        rw [add_mul, smul_mul_assoc, xOf_ground_diff_mul_flatSummandEmbedding, smul_zero,
          add_zero]) hℓB

/-! ### The induction -/

/-- The total size `∑_j |E(N_j)|` of the ground sets of the factors of a list. -/
noncomputable def groundSize (L : List (ChowFactor α)) : ℕ :=
  (L.map fun N => N.matroid.E.ncard).sum

/-- **The induction step.** Let `L` be a list of factors (`ChowFactor α`). If every list `L'` of
factors for which `chowList L'` has smaller dimension than `chowList L`, and every list `L'` for
which `chowList L'` has the same dimension as `chowList L` and `L'` has smaller total ground set
size (`groundSize`) than `L`, satisfies the Hodge–Riemann relations for its ample classes
(`AmpleHodgeRiemann L'`), then `L` satisfies the Hodge–Riemann relations for its ample classes
(`AmpleHodgeRiemann L`). -/
theorem ampleHodgeRiemann_of_forall_lt (L : List (ChowFactor α))
    (ih : ∀ L' : List (ChowFactor α), (chowList L').dim < (chowList L).dim →
      AmpleHodgeRiemann L')
    (ih' : ∀ L' : List (ChowFactor α), (chowList L').dim = (chowList L).dim →
      groundSize L' < groundSize L → AmpleHodgeRiemann L') :
    AmpleHodgeRiemann L := by
  classical
  by_cases h0 : (chowList L).dim = 0
  · exact fun ℓ _ => hodgeRiemann_chowList_of_dim_eq_zero L h0 ℓ
  obtain ⟨N, hN, hpos⟩ : ∃ N ∈ L, 0 < N.rank := by
    by_contra h
    push Not at h
    refine h0 ?_
    rw [dim_chowList]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨N, hN, rfl⟩ := List.mem_map.1 hx
    exact Nat.le_zero.1 (h N hN)
  have hperm := List.perm_cons_erase hN
  have hdim := dim_chowList_of_perm hperm
  have hsize : groundSize L = groundSize (N :: L.erase N) := (hperm.map _).sum_eq
  rw [ampleHodgeRiemann_iff_of_perm hperm]
  have ihN : ∀ L' : List (ChowFactor α),
      (chowList L').dim < (chowList (N :: L.erase N)).dim → AmpleHodgeRiemann L' :=
    fun L' h => ih L' (hdim ▸ h)
  have hE2 : ∀ i, (N.matroid.E \ {i}).Nonempty := by
    intro i
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have h1 := N.matroid.eRank_le_encard_ground
    have h2 : N.matroid.E.encard ≤ 1 := (Set.encard_le_encard h).trans (Set.encard_singleton i).le
    rw [N.eRank_eq] at h1
    have h3 : ((N.rank + 1 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by
      push_cast
      exact h1.trans h2
    have : N.rank + 1 ≤ 1 := by exact_mod_cast h3
    omega
  obtain ⟨i, hi⟩ : N.matroid.E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 := N.matroid.eRank_le_encard_ground
    rw [h, Set.encard_empty, N.eRank_eq] at h1
    simp at h1
  by_cases hic : N.matroid.IsColoop i
  · exact ampleHodgeRiemann_cons_of_isColoop N _ ihN hic (hE2 i)
  · refine ampleHodgeRiemann_cons_of_not_isColoop N _ ihN hi hic (hE2 i) fun hr' => ih' _ ?_ ?_
    · rw [hdim]
    · rw [hsize]
      have := Set.ncard_sdiff_singleton_lt_of_mem hi N.matroid.ground_finite
      simp only [groundSize, List.map_cons, List.sum_cons, _root_.Matroid.delete_ground]
      omega

/-- **The Hodge–Riemann relations for tensor products of matroid Chow rings.** For every list `L` of
factors (`ChowFactor α`), `chowList L` satisfies the Hodge–Riemann relations (`HodgeRiemann`,
for its grading, dimension and degree map) for every ample class $\ell$ (`IsAmple L ℓ`).

Source: Adiprasito, Huh and Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188
(2018), Theorem 1.4 (2), in the tensor product form of BHMPW, arXiv:2002.03341, Section 4. -/
theorem ampleHodgeRiemann_chowList (L : List (ChowFactor α)) : AmpleHodgeRiemann L := by
  suffices H : ∀ d n (L : List (ChowFactor α)), (chowList L).dim = d → groundSize L = n →
      AmpleHodgeRiemann L from H _ _ L rfl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro L hd hn
      exact ampleHodgeRiemann_of_forall_lt L (fun L' h => ihd _ (hd ▸ h) _ L' rfl rfl)
        (fun L' h h' => ihn _ (hn ▸ h') L' (h.trans hd) rfl)

end MathlibExt.Combinatorics.Matroid.Chow
