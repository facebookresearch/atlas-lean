/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# Four labels on a planar blob frontier

We compare square charts of the *same* labeled topological space. Opposite corners cannot become
adjacent in another chart: two disjoint sides in the second chart would give crossing paths in
the first. Cutting the circular order at one label then reduces reconstruction to betweenness
on a finite chain. These are the separation and ordering steps, not an assertion that the outer
face of a given biconnected graph admits the charts, nor a reconstruction from induced networks.
-/

@[expose] public section

namespace Phylogenetics.BlobFrontier

open Set
open scoped unitInterval

private theorem clip_fixed {s d : ℝ}
    (h₀ : s = 0 → 0 ≤ d) (h₁ : s = 1 → d ≤ 0)
    (h : max 0 (min 1 (s + d)) = s) : d = 0 := by
  by_cases hlo : s + d ≤ 0
  · rw [min_eq_right (by linarith), max_eq_left hlo] at h
    linarith [h₀ h.symm]
  by_cases hhi : 1 ≤ s + d
  · rw [min_eq_left hhi, max_eq_right zero_le_one] at h
    linarith [h₁ h.symm]
  rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)] at h
  linarith

private theorem square_crossing (p q : I → I × I) (hp : Continuous p) (hq : Continuous q)
    (hp₀ : (p 0).1 = 0) (hp₁ : (p 1).1 = 1) (hq₀ : (q 0).2 = 0) (hq₁ : (q 1).2 = 1) :
    ∃ s t, p s = q t := by
  let clip := projIcc (0 : ℝ) 1 zero_le_one
  let P (w : ℝ × ℝ) := p (clip w.1)
  let Q (w : ℝ × ℝ) := q (clip w.2)
  let F (w : ℝ × ℝ) : ℝ × ℝ :=
    (clip (w.1 + ((Q w).1.val - (P w).1.val)), clip (w.2 + ((P w).2.val - (Q w).2.val)))
  have hF : Continuous F := by dsimp [F, P, Q, clip]; fun_prop
  obtain ⟨w, hw, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (K := (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
    ⟨(0, 0), unitInterval.zero_mem, unitInterval.zero_mem⟩ hF.continuousOn
    (show MapsTo F _ _ from fun _ _ ↦ ⟨(clip _).property, (clip _).property⟩)
  have hc₀ : clip 0 = 0 := projIcc_val zero_le_one (0 : I)
  have hc₁ : clip 1 = 1 := projIcc_val zero_le_one (1 : I)
  have hx := clip_fixed (s := w.1) (d := (Q w).1.val - (P w).1.val)
    (fun h ↦ by simp only [P, h, hc₀, hp₀]; exact sub_nonneg.mpr (Q w).1.property.1)
    (fun h ↦ by simp only [P, h, hc₁, hp₁]; exact sub_nonpos.mpr (Q w).1.property.2)
    (congrArg Prod.fst hfix)
  have hy := clip_fixed (s := w.2) (d := (P w).2.val - (Q w).2.val)
    (fun h ↦ by simp only [Q, h, hc₀, hq₀]; exact sub_nonneg.mpr (P w).2.property.1)
    (fun h ↦ by simp only [Q, h, hc₁, hq₁]; exact sub_nonpos.mpr (P w).2.property.2)
    (congrArg Prod.snd hfix)
  exact ⟨clip w.1, clip w.2, Prod.ext (Subtype.ext (sub_eq_zero.mp hx).symm)
    (Subtype.ext (sub_eq_zero.mp hy))⟩

/-- Four marked points `o,x,y,z` of a topological space have a **frontier square chart** in that
order if the space is homeomorphic to a subset of the closed unit square containing all four
sides, taking the points respectively to the lower left, lower right, upper right and upper left
corners. The subset need not be the whole square.

Sources: Rhodes, Baños, Xu and Ané, *Identifying circular orders for blobs in phylogenetic
networks*, arXiv:2402.11693, Definitions 6–8 and proof of Theorem 4.1; square formulation here. -/
def HasSquareChart {X : Type*} [TopologicalSpace X] (o x y z : X) : Prop :=
  ∃ (K : Set (I × I)) (e : X ≃ₜ K),
    (∀ t : I, (t, 0) ∈ K ∧ (1, t) ∈ K ∧ (t, 1) ∈ K ∧ (0, t) ∈ K) ∧
    (e o).val = (0, 0) ∧ (e x).val = (1, 0) ∧ (e y).val = (1, 1) ∧ (e z).val = (0, 1)

/-- If four marked points of a topological space have a frontier square chart in order
`o,x,y,z`, they have no such chart in order `o,y,z,x`. In the latter chart the bottom and top
sides would join two pairs that are opposite corners in the first.

Sources: Rhodes, Baños, Xu and Ané, *Identifying circular orders for blobs in phylogenetic
networks*, arXiv:2402.11693, proof of Theorem 4.1; the square-chart obstruction is derived here. -/
theorem HasSquareChart.not_interlaced {X : Type*} [TopologicalSpace X] {o x y z : X}
    (h : HasSquareChart o x y z) : ¬ HasSquareChart o y z x := by
  obtain ⟨K, e, _, eo, ex, ey, ez⟩ := h
  rintro ⟨L, f, sides, fo, fy, fz, fx⟩
  let bot (t : I) : L := ⟨(t, 0), (sides t).1⟩
  let top (t : I) : L := ⟨(t, 1), (sides t).2.2.1⟩
  let g (v : L) : I × I := (e (f.symm v)).val
  have hg : Continuous g := continuous_subtype_val.comp (e.continuous.comp f.symm.continuous)
  have gb₀ : g (bot 0) = (0, 0) := by
    have h₀ : bot 0 = f o := Subtype.ext fo.symm
    simpa only [h₀, g, f.symm_apply_apply] using (show (e o).val = (0, 0) from eo)
  have gb₁ : g (bot 1) = (1, 1) := by
    have h₁ : bot 1 = f y := Subtype.ext fy.symm
    simp only [h₁, g, f.symm_apply_apply, ey]
  have gt₀ : g (top 0) = (1, 0) := by
    have h₀ : top 0 = f x := Subtype.ext fx.symm
    simp only [h₀, g, f.symm_apply_apply, ex]
  have gt₁ : g (top 1) = (0, 1) := by
    have h₁ : top 1 = f z := Subtype.ext fz.symm
    simp only [h₁, g, f.symm_apply_apply, ez]
  obtain ⟨s, t, heq⟩ := square_crossing (g ∘ bot) (g ∘ top)
    (hg.comp (by dsimp [bot]; fun_prop)) (hg.comp (by dsimp [top]; fun_prop))
    (congrArg Prod.fst gb₀) (congrArg Prod.fst gb₁) (congrArg Prod.snd gt₀)
    (congrArg Prod.snd gt₁)
  have hst : bot s = top t := f.symm.injective (e.injective (Subtype.ext heq))
  exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg (fun v : L ↦ v.val.2.val) hst)

private theorem monotone_perm_eq {n : ℕ} (f : Equiv.Perm (Fin n)) (hf : Monotone f)
    (i : Fin n) : f i = i := by
  let e : Fin n ≃o Fin n := ⟨f, (hf.strictMono_iff_injective.mpr f.injective).le_iff_le⟩
  exact Fin.ext (Fin.coe_orderIso_apply e i)

private theorem ranks_eq_or_rev {A : Type*} {n : ℕ} (r s : A ≃ Fin n)
    (h : ∀ a b c, r b ∈ uIoo (r a) (r c) → s b ∈ uIoo (s a) (s c)) :
    s = r ∨ s = r.trans Fin.revPerm := by
  let f := r.symm.trans s
  have hbetween (i j k : Fin n) (hk : k ∈ uIcc i j) : f k ∈ uIcc (f i) (f j) := by
    rcases eq_or_ne k i with rfl | hki
    · exact left_mem_uIcc
    rcases eq_or_ne k j with rfl | hkj
    · exact right_mem_uIcc
    have hstrict : k ∈ uIoo i j := by
      rw [uIoo_eq_union]
      rcases mem_uIcc.mp hk with ⟨hik, hkj'⟩ | ⟨hjk, hki'⟩
      · exact Or.inl ⟨lt_of_le_of_ne hik hki.symm, lt_of_le_of_ne hkj' hkj⟩
      · exact Or.inr ⟨lt_of_le_of_ne hjk hkj.symm, lt_of_le_of_ne hki' hki⟩
    apply uIoo_subset_uIcc_self
    exact h (r.symm i) (r.symm k) (r.symm j) (by simpa only [r.apply_symm_apply] using hstrict)
  rcases monotone_or_antitone_iff_uIcc.mpr hbetween with hm | ha
  · left
    apply Equiv.ext
    intro a
    simpa [f] using monotone_perm_eq f hm (r a)
  · right
    have hm : Monotone (f.trans Fin.revPerm) := Fin.rev_anti.comp ha
    apply Equiv.ext
    intro a
    have hh := congrArg Fin.rev (monotone_perm_eq (f.trans Fin.revPerm) hm (r a))
    simpa [f, Fin.revPerm] using hh

/-- Let `o` be a marked point in a topological space `X`, and let `v` locate the other labels
of a finite set `A`. Let `r,s : A ≃ Fin n` rank these other labels after `o` in two traversals.
Suppose that for *each* rank and every triple with `b` strictly between `a` and `c`, there is
a frontier square chart of `X` with `o,v a,v b,v c` at successive corners. Then the ranks are
identical or one is the reversal of the other. Cutting at `o` has removed cyclic shifts.

Sources: Rhodes, Baños, Xu and Ané, *Identifying circular orders for blobs in phylogenetic
networks*, arXiv:2402.11693, Definition 6 and proof of Theorem 4.1; chart formulation here. -/
theorem ranks_eq_or_reverse_of_square_charts {X A : Type*} [TopologicalSpace X] {n : ℕ}
    (o : X) (v : A → X) (r s : A ≃ Fin n)
    (hr : ∀ a b c, r b ∈ uIoo (r a) (r c) → HasSquareChart o (v a) (v b) (v c))
    (hs : ∀ a b c, s b ∈ uIoo (s a) (s c) → HasSquareChart o (v a) (v b) (v c)) :
    s = r ∨ s = r.trans Fin.revPerm := by
  apply ranks_eq_or_rev r s
  intro a b c hb
  have hba : b ≠ a := by rintro rfl; exact left_notMem_uIoo hb
  have hbc : b ≠ c := by rintro rfl; exact right_notMem_uIoo hb
  have hac : a ≠ c := by rintro rfl; simp at hb
  have h₁ := s.injective.ne hba
  have h₂ := s.injective.ne hbc
  have h₃ := s.injective.ne hac
  rw [uIoo_eq_union, mem_union, mem_Ioo, mem_Ioo]
  by_contra hn
  have halt : s a ∈ uIoo (s b) (s c) ∨ s c ∈ uIoo (s b) (s a) := by
    simp only [uIoo_eq_union, mem_union, mem_Ioo] at hn ⊢
    omega
  rcases halt with ha | hc
  · exact (hr c b a (uIoo_comm (r a) (r c) ▸ hb)).not_interlaced (hs b a c ha)
  · exact (hr a b c hb).not_interlaced (hs b c a hc)

end Phylogenetics.BlobFrontier
