/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Subpath

/-!
# Spheres of dimension at least two are simply connected

In a real inner product space `E` of dimension at least three, finite or not, the unit sphere is
simply connected (`simplyConnectedSpace_sphere`, stated with `Module.rank`, and
`simplyConnectedSpace_sphere_of_three_le_finrank` for finite dimension). The sphere is path
connected by Mathlib's `isPathConnected_sphere`. To contract a loop, cut it into finitely many
pieces that each stay at distance less than one from their starting point, and replace each piece
by the normalised straight segment between its endpoints; this does not change the homotopy
class, because both paths avoid the antipode of the starting point, and the sphere minus a point
is homeomorphic by stereographic projection to a vector space. The new loop lies in finitely many
planes through the origin, so when `E` has dimension at least three it misses some point of the
sphere, and it can be contracted in the sphere minus that point.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition A.68 (b).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The segment between two points of the unit sphere that are not antipodal avoids the origin. -/
private theorem segment_ne_zero {p q : Metric.sphere (0 : E) 1}
    (h : (q : E) ≠ -(p : E)) (t : I) :
    (1 - (t : ℝ)) • (p : E) + (t : ℝ) • (q : E) ≠ 0 := by
  intro hzero
  have ht0 : (0:ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases hs : (t : ℝ) = 0
  · rw [hs] at hzero
    simp only [sub_zero, one_smul, zero_smul, add_zero] at hzero
    have hp := norm_eq_of_mem_sphere p
    rw [hzero] at hp
    simp at hp
  · have hseq : (t : ℝ) • (q : E) = -((1 - (t : ℝ)) • (p : E)) := by
      have hA : (1 - (t : ℝ)) • (p : E) = -((t : ℝ) • (q : E)) :=
        add_eq_zero_iff_eq_neg.mp hzero
      rw [hA, neg_neg]
    have hqeq : (q : E) = (-((1 - (t : ℝ)) / (t : ℝ))) • (p : E) := by
      have hscalar : -((t : ℝ)⁻¹ * (1 - (t : ℝ))) =
          -((1 - (t : ℝ)) / (t : ℝ)) := by
        rw [div_eq_mul_inv, mul_comm]
      calc (q : E) = (t : ℝ)⁻¹ • ((t : ℝ) • (q : E)) :=
            (inv_smul_smul₀ hs (q : E)).symm
        _ = (t : ℝ)⁻¹ • (-((1 - (t : ℝ)) • (p : E))) := by rw [hseq]
        _ = (-((1 - (t : ℝ)) / (t : ℝ))) • (p : E) := by
            rw [smul_neg, smul_smul, ← neg_smul, hscalar]
    have hratio : (1 - (t : ℝ)) / (t : ℝ) = 1 := by
      have h3 := congrArg norm hqeq
      rw [norm_eq_of_mem_sphere q, norm_smul, norm_eq_of_mem_sphere p,
        Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (div_nonneg (by linarith) (by linarith)), mul_one] at h3
      exact h3.symm
    apply h
    rw [hqeq, hratio]
    simp

/-- The path on the unit sphere from `p` to a point `q ≠ -p` obtained by normalising the straight
segment from `p` to `q`. -/
private noncomputable def chordPath {p q : Metric.sphere (0 : E) 1}
    (h : (q : E) ≠ -(p : E)) : Path p q where
  toFun t :=
    ⟨‖(1 - (t : ℝ)) • (p : E) + (t : ℝ) • (q : E)‖⁻¹ •
      ((1 - (t : ℝ)) • (p : E) + (t : ℝ) • (q : E)), by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, norm_inv,
        norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (segment_ne_zero h t))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hseg : Continuous fun t : I =>
        (1 - (t : ℝ)) • (p : E) + (t : ℝ) • (q : E) := by fun_prop
    exact (hseg.norm.inv₀
      (fun t => norm_ne_zero_iff.mpr (segment_ne_zero h t))).smul hseg
  source' := by
    apply Subtype.ext
    change ‖(1 - ((0 : I) : ℝ)) • (p : E) + ((0 : I) : ℝ) • (q : E)‖⁻¹ •
        ((1 - ((0 : I) : ℝ)) • (p : E) + ((0 : I) : ℝ) • (q : E)) = (p : E)
    simp [norm_eq_of_mem_sphere p]
  target' := by
    apply Subtype.ext
    change ‖(1 - ((1 : I) : ℝ)) • (p : E) + ((1 : I) : ℝ) • (q : E)‖⁻¹ •
        ((1 - ((1 : I) : ℝ)) • (p : E) + ((1 : I) : ℝ) • (q : E)) = (q : E)
    simp [norm_eq_of_mem_sphere q]

/-- The unit sphere with one point removed is simply connected, being homeomorphic by stereographic
projection to a real vector space. -/
private theorem simplyConnectedSpace_stereographic_source (v : Metric.sphere (0 : E) 1) :
    SimplyConnectedSpace (stereographic (norm_eq_of_mem_sphere v)).source := by
  let e := (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ (ℝ ∙ (v : E))ᗮ)
  have : ContractibleSpace (stereographic (norm_eq_of_mem_sphere v)).source :=
    e.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

/-- Two vectors cannot span a space of dimension greater than two. -/
private theorem span_pair_ne_top (hE : 2 < Module.rank ℝ E) (a b : E) :
    Submodule.span ℝ ({a, b} : Set E) ≠ ⊤ := by
  intro htop
  have h : Module.rank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
    refine (rank_span_le _).trans ?_
    calc Cardinal.mk ({a, b} : Set E) ≤ Cardinal.mk ({b} : Set E) + 1 := Cardinal.mk_insert_le
      _ = 2 := by rw [Cardinal.mk_singleton, one_add_one_eq_two]
  rw [htop, rank_top] at h
  exact (not_lt.2 h) hE

/-- If two points `p` and `q` of the unit sphere are at distance less than one, every point of the
chord path from `p` to `q` has positive inner product with `p`. -/
private theorem inner_chordPath_pos {p q : Metric.sphere (0 : E) 1}
    (h : (q : E) ≠ -(p : E)) (hd : dist (q : E) (p : E) < 1) (s : I) :
    0 < inner ℝ (chordPath h s : E) (p : E) := by
  have hp : ‖(p : E)‖ = 1 := (norm_eq_of_mem_sphere _)
  have hq : ‖(q : E)‖ = 1 := (norm_eq_of_mem_sphere _)
  have hqp : (1 : ℝ) / 2 < inner ℝ (q : E) (p : E) := by
    have hdist : dist (q : E) (p : E) = ‖(q : E) - (p : E)‖ := dist_eq_norm _ _
    have hsq : ‖(q : E) - (p : E)‖ ^ 2 = 2 - 2 * inner ℝ (q : E) (p : E) := by
      rw [norm_sub_sq_real, hp, hq]
      ring
    have hlt : ‖(q : E) - (p : E)‖ ^ 2 < 1 := by
      rw [hdist] at hd
      have hnn : (0:ℝ) ≤ ‖(q : E) - (p : E)‖ := norm_nonneg _
      nlinarith [hd, hnn]
    rw [hsq] at hlt
    linarith
  have hs0 : (0:ℝ) ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hinv : (0:ℝ) < ‖(1 - (s : ℝ)) • (p : E) + (s : ℝ) • (q : E)‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (segment_ne_zero h s))
  have hseg : (0:ℝ) < inner ℝ ((1 - (s : ℝ)) • (p : E) + (s : ℝ) • (q : E)) (p : E) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hp]
    nlinarith [hqp, hs0, hs1]
  change 0 < inner ℝ (‖(1 - (s : ℝ)) • (p : E) + (s : ℝ) • (q : E)‖⁻¹ •
      ((1 - (s : ℝ)) • (p : E) + (s : ℝ) • (q : E))) (p : E)
  rw [real_inner_smul_left]
  exact mul_pos hinv hseg

/-- A path in the unit sphere that avoids the projection point, seen as a path in the source of
the stereographic projection. -/
private noncomputable def pathToSource {v : Metric.sphere (0 : E) 1} {x y : Metric.sphere (0 : E) 1}
    (γ : Path x y)
    (h : ∀ s, γ s ∈ (stereographic (norm_eq_of_mem_sphere v)).source) :
    Path (⟨x, by have hs := h 0; rwa [γ.source] at hs⟩ :
        (stereographic (norm_eq_of_mem_sphere v)).source)
      (⟨y, by have hs := h 1; rwa [γ.target] at hs⟩ :
        (stereographic (norm_eq_of_mem_sphere v)).source) where
  toFun s := ⟨γ s, h s⟩
  continuous_toFun := Continuous.subtype_mk γ.continuous _
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

/-- Composing `pathToSource` with the inclusion of the source into the sphere returns the path
it started from. -/
private theorem pathToSource_map_val {v : Metric.sphere (0 : E) 1} {x y : Metric.sphere (0 : E) 1}
    (γ : Path x y)
    (h : ∀ s, γ s ∈ (stereographic (norm_eq_of_mem_sphere v)).source) :
    (pathToSource γ h).map (f := Subtype.val) continuous_subtype_val = γ := by
  ext s
  rfl

/-- A piece of a path in the unit sphere that stays at distance less than one from its starting
point is homotopic, relative to its endpoints, to the chord path between its endpoints: both
paths avoid the antipode of the starting point. -/
private theorem subpath_homotopic_chordPath {x y : Metric.sphere (0 : E) 1} (γ : Path x y)
    (s0 s1 : I) (hle : s0 ≤ s1)
    (hdiam : ∀ u : I, s0 ≤ u → u ≤ s1 →
      dist ((γ u : E)) ((γ s0 : E)) < 1)
    (hanti : ((γ s1 : E)) ≠ -((γ s0 : E)))
    (hd : dist ((γ s1 : E)) ((γ s0 : E)) < 1) :
    (γ.subpath s0 s1).Homotopic (chordPath hanti) := by
  have hp0 : ‖(γ s0 : E)‖ = 1 := (norm_eq_of_mem_sphere _)
  set pv : Metric.sphere (0 : E) 1 := ⟨-((γ s0 : E)), by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_neg]
    exact (norm_eq_of_mem_sphere _)⟩ with hpvdef
  have : SimplyConnectedSpace (stereographic (norm_eq_of_mem_sphere pv)).source :=
    simplyConnectedSpace_stereographic_source pv
  have hmem : ∀ z : Metric.sphere (0 : E) 1, (z : E) ≠ -((γ s0 : E)) →
      z ∈ (stereographic (norm_eq_of_mem_sphere pv)).source := by
    intro z hz
    rw [stereographic_source]
    change z ∈ ({pv}ᶜ : Set (Metric.sphere (0 : E) 1))
    rw [Set.mem_compl_singleton_iff]
    intro hzeq
    apply hz
    have hval := congrArg Subtype.val hzeq
    exact hval
  have hdist2 : dist (-((γ s0 : E))) ((γ s0 : E)) = 2 := by
    have e : -((γ s0 : E)) - (γ s0 : E) = (-2 : ℝ) • (γ s0 : E) := by
      module
    rw [dist_eq_norm, e, norm_smul, (norm_eq_of_mem_sphere _), Real.norm_eq_abs]
    norm_num
  have hmem_sub : ∀ s, γ.subpath s0 s1 s ∈
      (stereographic (norm_eq_of_mem_sphere pv)).source := by
    intro s
    apply hmem
    have hpt : γ.subpath s0 s1 s ∈ Set.range (γ.subpath s0 s1) := ⟨s, rfl⟩
    rw [Path.range_subpath] at hpt
    obtain ⟨u, hu, hval⟩ := hpt
    rw [Set.uIcc_of_le hle] at hu
    have hdu := hdiam u hu.1 hu.2
    intro hcontra
    rw [← hval] at hcontra
    have hvalE : ((γ u : E)) = -((γ s0 : E)) := hcontra
    rw [hvalE] at hdu
    rw [hdist2] at hdu
    linarith
  have hmem_chord : ∀ s, chordPath hanti s ∈
      (stereographic (norm_eq_of_mem_sphere pv)).source := by
    intro s
    apply hmem
    intro hcontra
    have hpos := inner_chordPath_pos hanti hd s
    rw [hcontra, inner_neg_left, real_inner_self_eq_norm_sq, (norm_eq_of_mem_sphere _)] at hpos
    norm_num at hpos
  have hom := SimplyConnectedSpace.paths_homotopic
    (pathToSource (γ.subpath s0 s1) hmem_sub)
    (pathToSource (chordPath hanti) hmem_chord)
  have hmapped := hom.map ⟨Subtype.val, continuous_subtype_val⟩
  rwa [pathToSource_map_val, pathToSource_map_val] at hmapped

omit [InnerProductSpace ℝ E] in
/-- Every point visited by `Path.concat p F` is the start point `p 0` or is visited by one of the
paths `F k`. -/
private theorem range_concat_subset {n : ℕ} (p : Fin (n + 1) → Metric.sphere (0 : E) 1)
    (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) :
    Set.range (Path.concat p F) ⊆ (⋃ k, Set.range (F k)) ∪ {p 0} := by
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.refl_range]
    exact Set.subset_union_right
  | succ n ih =>
    intro z hz
    obtain ⟨s, rfl⟩ := hz
    have hs : (Path.concat p F) s =
        ((Path.concat (p ∘ Fin.castSucc) (fun k => F k.castSucc)).trans
          (F (Fin.last n))) s :=
      congrFun (congrArg DFunLike.coe (Path.concat_succ p F)) s
    rw [hs]
    by_cases hs2 : (s : ℝ) ≤ 1 / 2
    · have hval : ((Path.concat (p ∘ Fin.castSucc) (fun k => F k.castSucc)).trans
            (F (Fin.last n))) s =
          (Path.concat (p ∘ Fin.castSucc) (fun k => F k.castSucc))
            ⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs2⟩⟩ := by
        simp only [Path.trans_apply, hs2, ↓reduceDIte]
      rw [hval]
      have h2 := ih (p ∘ Fin.castSucc) (fun k => F k.castSucc)
        (Set.mem_range_self ⟨2 * (s : ℝ),
          (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs2⟩⟩)
      rcases h2 with h2 | h2
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h2
        exact Or.inl (Set.mem_iUnion.mpr ⟨k.castSucc, hk⟩)
      · exact Or.inr h2
    · have hval : ((Path.concat (p ∘ Fin.castSucc) (fun k => F k.castSucc)).trans
            (F (Fin.last n))) s =
          (F (Fin.last n))
            ⟨2 * (s : ℝ) - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp hs2).le, s.2.2⟩⟩ := by
        simp only [Path.trans_apply, hs2, ↓reduceDIte]
      rw [hval]
      exact Or.inl (Set.mem_iUnion.mpr ⟨Fin.last n, Set.mem_range_self _⟩)

/-- When `E` has rank greater than two, a loop in the unit sphere of `E` can be deformed to the
constant loop with its base point kept fixed. -/
private theorem loop_homotopic_refl (hE : 2 < Module.rank ℝ E)
    {b : Metric.sphere (0 : E) 1} (γ : Path b b) :
    γ.Homotopic (Path.refl b) := by
  classical
  -- Cut the unit interval into `N` equal pieces on which `γ` moves by less than one.
  have hcont : Continuous fun s : I => ((γ s : Metric.sphere (0 : E) 1) : E) :=
    continuous_subtype_val.comp γ.continuous
  have hUC : UniformContinuous fun s : I => ((γ s : Metric.sphere (0 : E) 1) : E) :=
    CompactSpace.uniformContinuous_of_continuous hcont
  obtain ⟨δ, hδpos, hδprop⟩ :=
    (Metric.uniformContinuous_iff.mp hUC) 1 (by norm_num)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ)
  set N : ℕ := N0 + 1 with hNdef
  have hNpos : 0 < N := by rw [hNdef]; exact Nat.succ_pos _
  have hNreal : (0:ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNδ : (1:ℝ) / (N : ℝ) < δ := by
    have h1 : (1:ℝ) / δ < (N : ℝ) := by
      refine lt_of_lt_of_le hN0 ?_
      rw [hNdef]
      exact_mod_cast Nat.le_succ N0
    have h2 := one_div_lt_one_div_of_lt (one_div_pos.mpr hδpos) h1
    rwa [one_div_one_div] at h2
  set t : Fin (N + 1) → I := fun k => ⟨(k : ℝ) / (N : ℝ), ⟨
    div_nonneg (by exact_mod_cast Nat.zero_le _) (le_of_lt hNreal),
    by
      have hk : (k : ℝ) ≤ (N : ℝ) := by
        have hk2 : k.val ≤ N := Nat.lt_succ_iff.mp k.2
        exact_mod_cast hk2
      exact (div_le_one hNreal).mpr hk⟩⟩ with htdef
  have htval : ∀ k : Fin (N + 1), ((t k : I) : ℝ) = (k : ℝ) / (N : ℝ) :=
    fun k => rfl
  have ht0 : t 0 = 0 := by
    apply Subtype.ext
    change ((t 0 : I) : ℝ) = 0
    rw [htval]
    simp
  have htlast : t (Fin.last N) = 1 := by
    apply Subtype.ext
    change ((t (Fin.last N) : I) : ℝ) = 1
    rw [htval]
    have hlast : ((Fin.last N : Fin (N + 1)) : ℝ) = (N : ℝ) := by
      simp
    rw [hlast]
    exact div_self (ne_of_gt hNreal)
  have htle : ∀ k : Fin N, t k.castSucc ≤ t k.succ := by
    intro k
    change ((t k.castSucc : I) : ℝ) ≤ ((t k.succ : I) : ℝ)
    rw [htval, htval]
    have hnum : ((k.castSucc : Fin (N + 1)) : ℝ) ≤ ((k.succ : Fin (N + 1)) : ℝ) := by
      have h1 : (k.castSucc).val ≤ (k.succ).val := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        exact Nat.le_succ _
      exact_mod_cast h1
    gcongr
  have hdiam : ∀ k : Fin N, ∀ u : I, t k.castSucc ≤ u → u ≤ t k.succ →
      dist ((γ u : E)) ((γ (t k.castSucc) : E)) < 1 := by
    intro k u hu1 hu2
    have hr1 : ((t k.castSucc : I) : ℝ) ≤ (u : ℝ) := hu1
    have hr2 : (u : ℝ) ≤ ((t k.succ : I) : ℝ) := hu2
    have hdistI : dist u (t k.castSucc) < δ := by
      have hd1 : dist u (t k.castSucc) = (u : ℝ) - ((t k.castSucc : I) : ℝ) := by
        change dist (u : ℝ) ((t k.castSucc : I) : ℝ) = _
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr1)]
      rw [hd1]
      have hdiff : (u : ℝ) - ((t k.castSucc : I) : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by
        have hcs : ((k.castSucc : Fin (N + 1)) : ℝ) = (k : ℝ) := by simp
        have hsc : ((k.succ : Fin (N + 1)) : ℝ) = (k : ℝ) + 1 := by
          have hv : (k.succ).val = k.val + 1 := Fin.val_succ k
          change ((k.succ.val : ℕ) : ℝ) = (k : ℝ) + 1
          rw [hv]
          push_cast
          ring
        have hr2' : (u : ℝ) ≤ ((k : ℝ) + 1) / (N : ℝ) := by
          have htmp := hr2
          rw [htval, hsc] at htmp
          exact htmp
        have hgoal : (u : ℝ) - ((t k.castSucc : I) : ℝ) =
            (u : ℝ) - (k : ℝ) / (N : ℝ) := by
          rw [htval, hcs]
        have hstep : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) =
            (1 : ℝ) / (N : ℝ) := by
          rw [div_sub_div_same]
          congr 1
          ring
        rw [hgoal]
        linarith [hr2', hstep]
      exact lt_of_le_of_lt hdiff hNδ
    exact hδprop hdistI
  -- On each piece the endpoints are not antipodal, and the piece is homotopic to a chord.
  have hanti : ∀ k : Fin N, ((γ (t k.succ) : E)) ≠ -((γ (t k.castSucc) : E)) := by
    intro k hzero
    have hd := hdiam k (t k.succ) (htle k) le_rfl
    rw [hzero] at hd
    have hdist2 : dist (-((γ (t k.castSucc) : E))) ((γ (t k.castSucc) : E)) = 2 := by
      have e : -((γ (t k.castSucc) : E)) - (γ (t k.castSucc) : E) =
          (-2 : ℝ) • (γ (t k.castSucc) : E) := by module
      rw [dist_eq_norm, e, norm_smul, (norm_eq_of_mem_sphere _), Real.norm_eq_abs]
      norm_num
    rw [hdist2] at hd
    linarith
  have hdlast : ∀ k : Fin N,
      dist ((γ (t k.succ) : E)) ((γ (t k.castSucc) : E)) < 1 :=
    fun k => hdiam k (t k.succ) (htle k) le_rfl
  have hseg : ∀ k : Fin N,
      (γ.subpath (t k.castSucc) (t k.succ)).Homotopic
        (chordPath (hanti k)) :=
    fun k => subpath_homotopic_chordPath γ (t k.castSucc) (t k.succ) (htle k)
      (fun u hu1 hu2 => hdiam k u hu1 hu2) (hanti k) (hdlast k)
  have hb0 : b = γ (t 0) := by
    rw [ht0]
    exact γ.source.symm
  have hb1 : b = γ (t (Fin.last N)) := by
    rw [htlast]
    exact γ.target.symm
  set Γc : Path (γ (t 0)) (γ (t (Fin.last N))) :=
    Path.concat (γ ∘ t) (fun k => chordPath (hanti k)) with hΓcdef
  set Γb : Path b b := Γc.cast hb0 hb1 with hΓbdef
  have hγΓb : γ.Homotopic Γb := by
    have hsub : (Path.concat (γ ∘ t) (fun k =>
        γ.subpath (t k.castSucc) (t k.succ))).Homotopic
          (γ.subpath (t 0) (t (Fin.last N))) :=
      Path.Homotopic.concat_subpath γ t
    have hcc : (Path.concat (γ ∘ t) (fun k =>
        γ.subpath (t k.castSucc) (t k.succ))).Homotopic Γc :=
      Path.Homotopic.concat_hcomp (γ ∘ t)
        (fun k => γ.subpath (t k.castSucc) (t k.succ))
        (fun k => chordPath (hanti k)) hseg
    have hΓsub : Γc.Homotopic (γ.subpath (t 0) (t (Fin.last N))) :=
      hcc.symm.trans hsub
    have hcast : Γb.Homotopic
        ((γ.subpath (t 0) (t (Fin.last N))).cast hb0 hb1) :=
      ⟨hΓsub.some.pathCast hb0 hb1⟩
    have hsubcast_eq : (γ.subpath (t 0) (t (Fin.last N))).cast hb0 hb1 = γ := by
      ext s
      have hcoe : ((γ.subpath (t 0) (t (Fin.last N))).cast hb0 hb1) s =
          γ (Set.Icc.convexComb (t 0) (t (Fin.last N)) s) := rfl
      rw [hcoe]
      have harg : Set.Icc.convexComb (t 0) (t (Fin.last N)) s = s := by
        apply Subtype.ext
        change ((Set.Icc.convexComb (t 0) (t (Fin.last N)) s : I) : ℝ) = (s : ℝ)
        rw [ht0, htlast]
        simp [Set.Icc.convexComb]
      rw [harg]
    rw [hsubcast_eq] at hcast
    exact hcast.symm
  -- The chord loop lies in finitely many planes through the origin, so it misses a point `v`.
  set W : Fin N → Submodule ℝ E := fun k =>
    Submodule.span ℝ ({((γ (t k.castSucc) : E)), ((γ (t k.succ) : E))} : Set E) with hWdef
  have hWne : ∀ k : Fin N, W k ≠ ⊤ := fun k => span_pair_ne_top hE _ _
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hWne
  have hw0 : w ≠ 0 := by
    intro hwz
    apply hw ⟨0, hNpos⟩
    rw [hwz]
    exact Submodule.zero_mem _
  set v : Metric.sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)⟩ with hvdef
  have hvE : (v : E) = ‖w‖⁻¹ • w := rfl
  have hvW : ∀ k : Fin N, (v : E) ∉ W k := by
    intro k hvk
    apply hw k
    have hweq : w = ‖w‖ • (v : E) := by
      rw [hvE]
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw0) w).symm
    rw [hweq]
    exact Submodule.smul_mem _ _ hvk
  have hmiss : ∀ s : I, Γb s ≠ v := by
    intro s hs
    have hval : Γb s = Γc s := rfl
    rw [hval] at hs
    have hrange := range_concat_subset (γ ∘ t)
      (fun k => chordPath (hanti k)) (Set.mem_range_self s)
    rcases hrange with hrange | hrange
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hrange
      obtain ⟨u, hu⟩ := hk
      have hchordW : ((chordPath (hanti k) u : Metric.sphere (0 : E) 1) : E) ∈
          W k := by
        have hchordEq : ((chordPath (hanti k) u : Metric.sphere (0 : E) 1) : E) =
            ‖(1 - (u : ℝ)) • ((γ (t k.castSucc) : E)) +
              (u : ℝ) • ((γ (t k.succ) : E))‖⁻¹ •
              ((1 - (u : ℝ)) • ((γ (t k.castSucc) : E)) +
                (u : ℝ) • ((γ (t k.succ) : E))) := rfl
        rw [hchordEq]
        apply Submodule.smul_mem
        apply Submodule.add_mem
        · apply Submodule.smul_mem
          exact Submodule.subset_span (Set.mem_insert _ _)
        · apply Submodule.smul_mem
          exact Submodule.subset_span (by simp)
      apply hvW k
      have hvEq : (v : E) =
          ((chordPath (hanti k) u : Metric.sphere (0 : E) 1) : E) := by
        rw [← hs, ← hu]
      rw [hvEq]
      exact hchordW
    · have hs0 : Γc s = γ (t 0) := Set.mem_singleton_iff.mp hrange
      apply hvW ⟨0, hNpos⟩
      have hvEq : (v : E) = ((γ (t 0) : Metric.sphere (0 : E) 1) : E) := by
        rw [← hs, hs0]
      rw [hvEq]
      exact Submodule.subset_span (Set.mem_insert _ _)
  have hbv : b ≠ v := by
    intro hbeq
    apply hvW ⟨0, hNpos⟩
    have hvEq : (v : E) = ((γ (t 0) : Metric.sphere (0 : E) 1) : E) := by
      have h1 : (v : E) = (b : E) := by rw [← hbeq]
      rw [h1]
      exact congrArg Subtype.val hb0
    rw [hvEq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  -- In the sphere with `v` removed, which is simply connected, the chord loop is trivial.
  have : SimplyConnectedSpace (stereographic (norm_eq_of_mem_sphere v)).source :=
    simplyConnectedSpace_stereographic_source v
  have hΓmem : ∀ s : I, Γb s ∈
      (stereographic (norm_eq_of_mem_sphere v)).source := by
    intro s
    rw [stereographic_source]
    change Γb s ∈ ({v}ᶜ : Set (Metric.sphere (0 : E) 1))
    rw [Set.mem_compl_singleton_iff]
    exact hmiss s
  have hom := SimplyConnectedSpace.paths_homotopic (pathToSource Γb hΓmem)
    (Path.refl _)
  have hmapped := hom.map ⟨Subtype.val, continuous_subtype_val⟩
  rw [pathToSource_map_val] at hmapped
  exact hγΓb.trans hmapped

/-- Let `E` be a real inner product space whose dimension `Module.rank ℝ E` is greater than two,
possibly infinite. Then the unit sphere of `E` is simply connected. -/
theorem simplyConnectedSpace_sphere (hE : 2 < Module.rank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  have : PathConnectedSpace (sphere (0 : E) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (Cardinal.one_lt_two.trans hE) 0 zero_le_one)
  rw [simply_connected_iff_loops_nullhomotopic]
  exact ⟨this, fun _ γ ↦ loop_homotopic_refl hE γ⟩

/-- Let `E` be a real inner product space with `3 ≤ Module.finrank ℝ E` (so `E` is
finite-dimensional of dimension at least three). Then the unit sphere of `E` is simply connected. -/
theorem simplyConnectedSpace_sphere_of_three_le_finrank (hE : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  refine simplyConnectedSpace_sphere ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 2 < Module.finrank ℝ E by omega)
