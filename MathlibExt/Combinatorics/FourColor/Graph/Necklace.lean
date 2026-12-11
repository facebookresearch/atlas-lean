/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Faces
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The necklace of faces around a vertex

Let `R` be a planar rotation system of a 3-connected graph `G`, let `z` be a vertex and let
`t₀, t₁, …, t_{D-1}` be the darts leaving `z` in rotation order, `tᵣ = ρʳ t₀`. The face of `tᵣ`
runs `z, wᵣ₊₁, …, wᵣ, z`, where `wᵣ` is the head of `tᵣ`. Dropping `z` and `wᵣ₊₁` from it
leaves a set `Pᵣ` of vertices containing `wᵣ`. By the face lemmas of
`MathlibExt.Combinatorics.FourColor.Graph.Faces`, the sets `Pᵣ` avoid `z`, are pairwise
disjoint and connected, and `Pᵣ` is adjacent to `Pᵣ₊₁`: they form a necklace around `z`
(`exists_necklace`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm Function

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace RotationSystem

variable (R : RotationSystem G)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The tail of $\varphi(d)$ is the head of $\rho(d)$. -/
theorem fst_faceRot (d : G.Dart) : (R.faceRot d).fst = (R.rot d).snd := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Consecutive darts of a face leave adjacent vertices. -/
theorem adj_fst_faceRot (d : G.Dart) : G.Adj d.fst (R.faceRot d).fst := by
  have h := (R.rot d).adj
  rwa [R.fst_rot] at h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The tail of $\varphi^{-1}(d)$ is the head of $d$. -/
theorem fst_faceRot_symm (d : G.Dart) : (R.faceRot.symm d).fst = d.snd := by
  set e := R.faceRot.symm d
  have h : (R.rot e).symm = d := R.faceRot.apply_symm_apply d
  have h' : R.rot e = d.symm := by rw [← h, Dart.symm_symm]
  rw [← R.fst_rot e, h', Dart.fst_symm]

/-- The vertices left by the darts at positions `a, …, b` of the face of `t`. -/
def faceSeg (t : G.Dart) (a b : ℕ) : Set V :=
  {v | ∃ j, a ≤ j ∧ j ≤ b ∧ (R.faceRot^[j] t).fst = v}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A segment of a face is connected inside itself. -/
theorem faceSeg_connected (t : G.Dart) (a b : ℕ) :
    ∀ u ∈ R.faceSeg t a b, ∀ v ∈ R.faceSeg t a b,
      ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ R.faceSeg t a b := by
  have key : ∀ j, a ≤ j → j ≤ b → ∃ p : G.Walk (R.faceRot^[a] t).fst (R.faceRot^[j] t).fst,
      ∀ w ∈ p.support, w ∈ R.faceSeg t a b := by
    intro j haj hjb
    induction j, haj using Nat.le_induction with
    | base =>
      refine ⟨.nil, fun w hw => ⟨a, le_rfl, hjb, ?_⟩⟩
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact hw.symm
    | succ j haj ih =>
      obtain ⟨p, hp⟩ := ih (by omega)
      have hadj : G.Adj (R.faceRot^[j] t).fst (R.faceRot^[j + 1] t).fst := by
        rw [iterate_succ_apply']
        exact R.adj_fst_faceRot _
      refine ⟨p.concat hadj, fun w hw => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hp w hw
      · exact ⟨j + 1, by omega, hjb, rfl⟩
  rintro u ⟨i, hai, hib, rfl⟩ v ⟨j, haj, hjb, rfl⟩
  obtain ⟨p, hp⟩ := key i hai hib
  obtain ⟨q, hq⟩ := key j haj hjb
  refine ⟨p.reverse.append q, fun w hw => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
  rcases hw with hw | hw
  exacts [hp w hw, hq w hw]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The dart $\varphi^j(t)$ lies in the face of $t$. -/
theorem sameCycle_faceRot_iterate (t : G.Dart) (j : ℕ) : R.faceRot.SameCycle t (R.faceRot^[j] t) :=
  ⟨j, by rw [zpow_natCast, coe_pow]⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Iterating the rotation keeps the tail: $\rho^r(t)$ has the tail of $t$. -/
theorem fst_rot_iterate (t : G.Dart) (r : ℕ) : (R.rot^[r] t).fst = t.fst := by
  rw [← coe_pow]
  exact R.fst_rot_pow r t

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Every dart with the same tail as `t₀` is `ρʳ t₀` for some `r` below the period of `t₀`. -/
theorem exists_iterate_eq [Finite V] (t₀ s : G.Dart) (hs : s.fst = t₀.fst) :
    ∃ r < minimalPeriod R.rot t₀, R.rot^[r] t₀ = s := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  obtain ⟨k, hk⟩ := (R.sameCycle t₀ s hs.symm).exists_nat_pow_eq
  have hpos : 0 < minimalPeriod R.rot t₀ :=
    minimalPeriod_pos_of_mem_periodicPts (R.rot.injective.mem_periodicPts t₀)
  refine ⟨k % minimalPeriod R.rot t₀, Nat.mod_lt _ hpos, ?_⟩
  rw [iterate_mod_minimalPeriod_eq, ← coe_pow, hk]

/-- **The necklace of faces around a vertex.** In a planar rotation system of a 3-connected
graph, let $t_r = \rho^r(t_0)$ for $r < D$ be the darts leaving $z$ and $w_r$ the head of
$t_r$. There are sets $P_r$ of vertices with $w_r \in P_r$ and $z \notin P_r$, pairwise disjoint
and each connected inside itself, such that some vertex of $P_r$ is adjacent to some vertex of
$P_{(r+1) \bmod D}$. -/
theorem exists_necklace (hG : G.IsVertexConnected 3) (hp : R.toHypermap.Planar)
    (t₀ : G.Dart) :
    ∃ P : ℕ → Set V,
      (∀ r < minimalPeriod R.rot t₀, (R.rot^[r] t₀).snd ∈ P r) ∧
      (∀ r < minimalPeriod R.rot t₀, t₀.fst ∉ P r) ∧
      (∀ r < minimalPeriod R.rot t₀, ∀ r' < minimalPeriod R.rot t₀, r ≠ r' →
        Disjoint (P r) (P r')) ∧
      (∀ r < minimalPeriod R.rot t₀, ∀ u ∈ P r, ∀ v ∈ P r,
        ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ P r) ∧
      (∀ r < minimalPeriod R.rot t₀,
        ∃ a ∈ P r, ∃ b ∈ P ((r + 1) % minimalPeriod R.rot t₀), G.Adj a b) := by
  set D := minimalPeriod R.rot t₀ with hD
  set t : ℕ → G.Dart := fun r => R.rot^[r] t₀ with ht
  set m : ℕ → ℕ := fun r => minimalPeriod R.faceRot (t r) with hm
  refine ⟨fun r => R.faceSeg (t r) 2 (m r - 1), ?_⟩
  -- basic facts
  have hDpos : 0 < D := minimalPeriod_pos_of_mem_periodicPts
    (R.rot.injective.mem_periodicPts t₀)
  have hmpos : ∀ r, 0 < m r := fun r => minimalPeriod_pos_of_mem_periodicPts
    (R.faceRot.injective.mem_periodicPts (t r))
  have htfst : ∀ r, (t r).fst = t₀.fst := fun r => R.fst_rot_iterate t₀ r
  have htinj : ∀ r < D, ∀ r' < D, t r = t r' → r = r' := fun r hr r' hr' h =>
    (iterate_eq_iterate_iff_of_lt_minimalPeriod hr hr').mp h
  have htsucc : ∀ r, t ((r + 1) % D) = R.rot (t r) := by
    intro r
    simp only [ht]
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  -- the vertex `z` has a second neighbour, so `D ≥ 2`
  have hD2 : 2 ≤ D := by
    by_contra hlt
    have hD1 : D = 1 := by omega
    have hfix : R.rot t₀ = t₀ := by
      have := iterate_minimalPeriod (f := R.rot) (x := t₀)
      rwa [← hD, hD1, iterate_one] at this
    have hG2 : G.IsVertexConnected 2 := ⟨by have := hG.1; omega, fun S hS => hG.2 S (by omega)⟩
    have h2 := hG2.two_le_degree t₀.fst
    obtain ⟨w, hw, hwne⟩ : ∃ w, G.Adj t₀.fst w ∧ w ≠ t₀.snd := by
      by_contra hno
      push Not at hno
      have hsub : G.neighborFinset t₀.fst ⊆ {t₀.snd} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        simpa using hno w hw
      have := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree, Finset.card_singleton] at this
      omega
    exact R.rot_ne_self_of_adj hw hwne hfix
  have hrotne : ∀ r, R.rot (t r) ≠ t r := by
    intro r h
    have h1 : t ((r + 1) % D) = t (r % D) := by
      rw [htsucc, h]
      simp only [ht]
      rw [iterate_mod_minimalPeriod_eq]
    have := htinj _ (Nat.mod_lt _ hDpos) _ (Nat.mod_lt _ hDpos) h1
    rw [Nat.add_mod] at this
    have hr := Nat.mod_lt r hDpos
    rcases Nat.lt_or_ge (r % D + 1 % D) D with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Nat.one_mod_eq_one.mpr (by omega)] at this
      omega
    · rw [Nat.one_mod_eq_one.mpr (by omega)] at this hge
      have : (r % D + 1) % D = 0 := by
        rw [show r % D + 1 = D by omega, Nat.mod_self]
      omega
  -- faces through `z` have at least three darts
  have hm3 : ∀ r, 3 ≤ m r := by
    intro r
    have hper : R.faceRot^[m r] (t r) = t r := iterate_minimalPeriod
    have h1 : R.faceRot (t r) ≠ t r := by
      intro h
      have := congrArg (fun x : G.Dart => x.fst) h
      rw [fst_faceRot] at this
      exact (R.rot (t r)).snd_ne_fst (this.trans (R.fst_rot _).symm)
    by_contra hlt
    have hcases : m r = 1 ∨ m r = 2 := by have := hmpos r; omega
    rcases hcases with h | h
    · rw [h, iterate_one] at hper
      exact h1 hper
    · rw [h, iterate_succ_apply', iterate_one, faceRot_apply] at hper
      have h3 := congrArg (fun x : G.Dart => x.symm) hper
      simp only [Dart.symm_symm] at h3
      have h4 := congrArg (fun x : G.Dart => x.fst) h3
      rw [R.fst_rot, fst_faceRot, Dart.fst_symm] at h4
      apply hrotne r
      exact Dart.ext _ _ (Prod.ext (R.fst_rot _) h4)
  -- the last dart of the face of `t r` leaves `w r`
  have hlast : ∀ r, (R.faceRot^[m r - 1] (t r)).fst = (t r).snd := by
    intro r
    have hper : R.faceRot^[m r] (t r) = t r := iterate_minimalPeriod
    have : R.faceRot^[m r - 1] (t r) = R.faceRot.symm (t r) := by
      rw [Equiv.eq_symm_apply, ← iterate_succ_apply' (f := R.faceRot), Nat.succ_eq_add_one,
        Nat.sub_add_cancel (hmpos r)]
      exact hper
    rw [this, fst_faceRot_symm]
  -- darts of one face leaving one vertex coincide
  have hT1 : ∀ r i j, i < m r → j < m r →
      (R.faceRot^[i] (t r)).fst = (R.faceRot^[j] (t r)).fst → i = j := by
    intro r i j hi hj h
    by_contra hne
    have hne' : R.faceRot^[i] (t r) ≠ R.faceRot^[j] (t r) := fun h' =>
      hne ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp h')
    exact R.not_sameCycle_faceRot hG hp hne' h
      ((R.sameCycle_faceRot_iterate _ i).symm.trans (R.sameCycle_faceRot_iterate _ j))
  have hzP : ∀ r, t₀.fst ∉ R.faceSeg (t r) 2 (m r - 1) := by
    rintro r ⟨j, hj2, hjm, hj⟩
    have := hT1 r 0 j (hmpos r) (by omega) (by rw [iterate_zero, id, htfst, hj])
    omega
  refine ⟨fun r _ => ⟨m r - 1, by have := hm3 r; omega, le_rfl, hlast r⟩,
    fun r _ => hzP r, ?_, fun r _ => R.faceSeg_connected _ _ _, ?_⟩
  · -- disjointness, from the lemma on two faces
    intro r hr r' hr' hrr'
    rw [Set.disjoint_left]
    rintro u ⟨j, hj2, hjm, rfl⟩ ⟨j', hj'2, hj'm, hj'⟩
    have htt' : t r ≠ t r' := fun h => hrr' (htinj r hr r' hr' h)
    have hu : (R.faceRot^[j] (t r)).fst ≠ (t r).fst := by
      rw [htfst]
      exact fun h => hzP r ⟨j, hj2, hjm, h⟩
    rcases R.faceRot_two_faces hG hp htt' ((htfst r).trans (htfst r').symm) hj'.symm hu
      (R.sameCycle_faceRot_iterate _ j) (R.sameCycle_faceRot_iterate _ j') with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- `t r = ρ (t r')`: the face of `t r'` meets `w r` at its first dart
      have hfirst : (R.faceRot^[1] (t r')).fst = (R.faceRot^[j'] (t r')).fst := by
        rw [iterate_one, fst_faceRot, ← h1, h2, hj']
      have := hT1 r' 1 j' (by have := hm3 r'; omega) (by omega) hfirst
      omega
    · have hfirst : (R.faceRot^[1] (t r)).fst = (R.faceRot^[j] (t r)).fst := by
        rw [iterate_one, fst_faceRot, ← h1, h2]
      have := hT1 r 1 j (by have := hm3 r; omega) (by omega) hfirst
      omega
  · -- consecutive beads are adjacent
    intro r _
    refine ⟨(R.faceRot^[2] (t r)).fst, ⟨2, le_rfl, by have := hm3 r; omega, rfl⟩,
      (t ((r + 1) % D)).snd, ⟨m _ - 1, by have := hm3 ((r + 1) % D); omega, le_rfl, hlast _⟩, ?_⟩
    have h := R.adj_fst_faceRot (R.faceRot (t r))
    rw [fst_faceRot] at h
    have h2 : R.faceRot^[2] (t r) = R.faceRot (R.faceRot (t r)) := rfl
    rw [htsucc, h2]
    exact h.symm

end RotationSystem

end MetaMathlibExt.FourColor
