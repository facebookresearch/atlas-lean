/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.PeriodicPlanar.Sheffield.HalfPlaneCage

/-!
# First and last contacts of a planar path with a line

For a continuous path in `ℝ²` and a coordinate line `{z i = a}` that it reaches, the first and
last contact times and the excursions of the path on one side of the line.

## i. Overview

If a path starts on one side of the line and ends on the other, there is a first contact time
`t` with the line, and the subpath before `t` stays on the starting side; symmetrically for the
last contact and the subpath after it. If a path starts and ends below the line and visits
`{z i ≥ a}` at time `t`, the last contact before `t` and the first contact after `t` cut out an
excursion from the line to the line staying in `{z i ≥ a}` (and symmetrically for lower
excursions). These are the topological inputs of the crosscut arguments; all results are
proved unconditionally.

## ii. Key results

- `exists_first_line_contact_prefix_in_halfPlane`, `exists_last_line_contact_suffix_in_halfPlane`.
- `exists_upper_line_excursion_path`, `exists_lower_line_excursion_path`.

## iii. Table of contents

- A. First and last contacts
- B. Excursions above and below a line

## iv. References

None beyond those in the imported modules.
-/

@[expose] public section

open Set

namespace StatMech.FK.PeriodicPlanar.ContinuousHalfPlaneCrosscut

/-! ## A. First and last contacts -/

/-- Let `P` be a side of the line `{z i = a}`: a condition on the `i`-th coordinate that holds
at `a` and such that every path from a point in `P` to a point outside `P` meets the line. If
`P (gamma e i)` holds and `t` lies between `e` and every parameter `v` with `gamma v i = a`, then
`P (z i)` holds for every point `z` of `gamma` between `e` and `t`. -/
private lemma forall_side_of_nearest_line_contact
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (P : Real -> Prop) (hPa : P a)
    (hivt : forall {x y : Fin 2 -> Real} (p : Path x y), P (x i) -> ¬ P (y i) ->
      exists s, p s i = a)
    (e t : unitInterval) (he : P (gamma e i))
    (hnearest : forall v : unitInterval, gamma v i = a -> t ∈ uIcc e v) :
    forall z : Fin 2 -> Real, z ∈ gamma '' uIcc e t -> P (z i) := by
  rintro _ ⟨u, hu, rfl⟩
  by_contra hnot
  obtain ⟨s, hs⟩ := hivt (gamma.subpath e u) (by simpa using he) (by simpa using hnot)
  obtain ⟨v, hv, hvs⟩ : gamma.subpath e u s ∈ gamma '' uIcc e u :=
    Path.range_subpath gamma e u ▸ mem_range_self s
  have hvLine : gamma v i = a := by
    rw [hvs]
    exact hs
  have huv : u = v :=
    Set.eq_of_mem_uIcc_of_mem_uIcc' (uIcc_subset_uIcc_left (hnearest v hvLine) hu) hv
  have huLine : gamma u i = a := by simpa [huv] using hvLine
  exact hnot (by rwa [huLine])

lemma exists_first_line_contact_prefix_in_halfPlane
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : start i <= a)
    (hfinish : a <= finish i) :
    exists t : unitInterval,
      gamma t i = a /\
      (forall u : unitInterval, gamma u i = a -> t <= u) /\
      Set.range (gamma.subpath 0 t) <= Set.range gamma /\
      forall z : Fin 2 -> Real,
        z ∈ Set.range (gamma.subpath 0 t) -> z i <= a := by
  obtain ⟨u, hu⟩ := exists_parameter_coord_eq gamma i a hstart hfinish
  obtain ⟨t, ht, htfirst⟩ :=
    exists_first_parameter_coord_eq gamma i a ⟨u, hu⟩
  refine ⟨t, ht, htfirst, ?_⟩
  rw [Path.range_subpath]
  exact ⟨image_subset_range _ _,
    forall_side_of_nearest_line_contact gamma i a (· <= a) le_rfl
      (fun p hx hy => exists_parameter_coord_eq p i a hx (not_le.mp hy).le)
      0 t (by simpa using hstart)
      (fun v hv => mem_uIcc_of_le unitInterval.nonneg' (htfirst v hv))⟩

lemma exists_last_line_contact_suffix_in_halfPlane
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : start i <= a)
    (hfinish : a <= finish i) :
    exists t : unitInterval,
      gamma t i = a /\
      (forall u : unitInterval, gamma u i = a -> u <= t) /\
      Set.range (gamma.subpath t 1) <= Set.range gamma /\
      forall z : Fin 2 -> Real,
        z ∈ Set.range (gamma.subpath t 1) -> a <= z i := by
  obtain ⟨u, hu⟩ := exists_parameter_coord_eq gamma i a hstart hfinish
  obtain ⟨t, ht, htlast⟩ :=
    exists_last_parameter_coord_eq gamma i a ⟨u, hu⟩
  refine ⟨t, ht, htlast, ?_⟩
  rw [Path.range_subpath, uIcc_comm]
  exact ⟨image_subset_range _ _,
    forall_side_of_nearest_line_contact gamma i a (a <= ·) le_rfl
      (fun p hx hy => exists_parameter_coord_eq_of_ge p i a hx (not_le.mp hy).le)
      1 t (by simpa using hfinish)
      (fun v hv => mem_uIcc_of_ge (htlast v hv) unitInterval.le_one')⟩

lemma exists_first_line_contact_prefix_in_upperHalfPlane
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : a <= start i)
    (hfinish : finish i <= a) :
    exists t : unitInterval,
      gamma t i = a /\
      (forall u : unitInterval, gamma u i = a -> t <= u) /\
      Set.range (gamma.subpath 0 t) <= Set.range gamma /\
      forall z : Fin 2 -> Real,
        z ∈ Set.range (gamma.subpath 0 t) -> a <= z i := by
  obtain ⟨u, hu⟩ := exists_parameter_coord_eq_of_ge
    gamma i a hstart hfinish
  obtain ⟨t, ht, htfirst⟩ :=
    exists_first_parameter_coord_eq gamma i a ⟨u, hu⟩
  refine ⟨t, ht, htfirst, ?_⟩
  rw [Path.range_subpath]
  exact ⟨image_subset_range _ _,
    forall_side_of_nearest_line_contact gamma i a (a <= ·) le_rfl
      (fun p hx hy => exists_parameter_coord_eq_of_ge p i a hx (not_le.mp hy).le)
      0 t (by simpa using hstart)
      (fun v hv => mem_uIcc_of_le unitInterval.nonneg' (htfirst v hv))⟩

lemma exists_last_line_contact_suffix_in_lowerHalfPlane
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : a <= start i)
    (hfinish : finish i <= a) :
    exists t : unitInterval,
      gamma t i = a /\
      (forall u : unitInterval, gamma u i = a -> u <= t) /\
      Set.range (gamma.subpath t 1) <= Set.range gamma /\
      forall z : Fin 2 -> Real,
        z ∈ Set.range (gamma.subpath t 1) -> z i <= a := by
  obtain ⟨u, hu⟩ := exists_parameter_coord_eq_of_ge
    gamma i a hstart hfinish
  obtain ⟨t, ht, htlast⟩ :=
    exists_last_parameter_coord_eq gamma i a ⟨u, hu⟩
  refine ⟨t, ht, htlast, ?_⟩
  rw [Path.range_subpath, uIcc_comm]
  exact ⟨image_subset_range _ _,
    forall_side_of_nearest_line_contact gamma i a (· <= a) le_rfl
      (fun p hx hy => exists_parameter_coord_eq p i a hx (not_le.mp hy).le)
      1 t (by simpa using hfinish)
      (fun v hv => mem_uIcc_of_ge (htlast v hv) unitInterval.le_one')⟩

/-! ## B. Excursions above and below a line -/

/-- Let `pref = gamma.subpath 0 t` and `suff = gamma.subpath t 1`, and let `P` be a condition on
the `i`-th coordinate. Given a contact `s` of `pref` with the line `{z i = a}` such that
`pref.subpath s 1` lies in `range pref` and satisfies `P`, and a contact `u` of `suff` with the
line such that `suff.subpath 0 u` lies in `range suff` and satisfies `P`, these two pieces are
paths from the line to `gamma t` and from `gamma t` to the line, both inside `range gamma` and
satisfying `P`. -/
private lemma exists_line_excursion_of_contacts
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (P : Real -> Prop) (t s u : unitInterval)
    (hs : gamma.subpath 0 t s i = a)
    (hsRange : Set.range ((gamma.subpath 0 t).subpath s 1) <= Set.range (gamma.subpath 0 t))
    (hsHalf : forall z : Fin 2 -> Real,
      z ∈ Set.range ((gamma.subpath 0 t).subpath s 1) -> P (z i))
    (hu : gamma.subpath t 1 u i = a)
    (huRange : Set.range ((gamma.subpath t 1).subpath 0 u) <= Set.range (gamma.subpath t 1))
    (huHalf : forall z : Fin 2 -> Real,
      z ∈ Set.range ((gamma.subpath t 1).subpath 0 u) -> P (z i)) :
    (∃ (lo hi : Fin 2 -> Real)
      (lower : Path lo (gamma t)) (upper : Path (gamma t) hi),
      lo i = a /\ hi i = a /\
      Set.range lower <= Set.range gamma /\
      Set.range upper <= Set.range gamma /\
      (forall z : Fin 2 -> Real, z ∈ Set.range lower -> P (z i)) /\
      (forall z : Fin 2 -> Real, z ∈ Set.range upper -> P (z i))) := by
  let pref := gamma.subpath 0 t
  let suff := gamma.subpath t 1
  let lower : Path (pref s) (gamma t) :=
    (pref.subpath s 1).cast rfl (by simp [pref])
  let upper : Path (gamma t) (suff u) :=
    (suff.subpath 0 u).cast (by simp [suff]) rfl
  have hlowerCoe : (lower : unitInterval -> Fin 2 -> Real) =
      pref.subpath s 1 := by
    rfl
  have hupperCoe : (upper : unitInterval -> Fin 2 -> Real) =
      suff.subpath 0 u := by
    rfl
  have hsubpathRange : forall x y : unitInterval,
      Set.range (gamma.subpath x y) <= Set.range gamma := by
    intro x y
    rw [Path.range_subpath]
    exact image_subset_range _ _
  refine ⟨pref s, suff u, lower, upper, hs, hu, ?_, ?_, ?_, ?_⟩
  · rw [hlowerCoe]
    exact hsRange.trans (hsubpathRange 0 t)
  · rw [hupperCoe]
    exact huRange.trans (hsubpathRange t 1)
  · rw [hlowerCoe]
    exact hsHalf
  · rw [hupperCoe]
    exact huHalf

lemma exists_upper_line_excursion
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : start i <= a)
    (hfinish : finish i <= a) (t : unitInterval)
    (ht : a <= gamma t i) :
    (∃ (lo hi : Fin 2 -> Real)
      (lower : Path lo (gamma t)) (upper : Path (gamma t) hi),
      lo i = a /\ hi i = a /\
      Set.range lower <= Set.range gamma /\
      Set.range upper <= Set.range gamma /\
      (forall z : Fin 2 -> Real, z ∈ Set.range lower -> a <= z i) /\
      (forall z : Fin 2 -> Real, z ∈ Set.range upper -> a <= z i)) := by
  obtain ⟨s, hs, _hsLast, hsRange, hsHalf⟩ :=
    exists_last_line_contact_suffix_in_halfPlane
      (gamma.subpath 0 t) i a (by simpa using hstart) (by simpa using ht)
  obtain ⟨u, hu, _huFirst, huRange, huHalf⟩ :=
    exists_first_line_contact_prefix_in_upperHalfPlane
      (gamma.subpath t 1) i a (by simpa using ht) (by simpa using hfinish)
  exact exists_line_excursion_of_contacts gamma i a (a <= ·) t s u
    hs hsRange hsHalf hu huRange huHalf

lemma exists_lower_line_excursion
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : a <= start i)
    (hfinish : a <= finish i) (t : unitInterval)
    (ht : gamma t i <= a) :
    (∃ (lo hi : Fin 2 -> Real)
      (lower : Path lo (gamma t)) (upper : Path (gamma t) hi),
      lo i = a /\ hi i = a /\
      Set.range lower <= Set.range gamma /\
      Set.range upper <= Set.range gamma /\
      (forall z : Fin 2 -> Real, z ∈ Set.range lower -> z i <= a) /\
      (forall z : Fin 2 -> Real, z ∈ Set.range upper -> z i <= a)) := by
  obtain ⟨s, hs, _hsLast, hsRange, hsHalf⟩ :=
    exists_last_line_contact_suffix_in_lowerHalfPlane
      (gamma.subpath 0 t) i a (by simpa using hstart) (by simpa using ht)
  obtain ⟨u, hu, _huFirst, huRange, huHalf⟩ :=
    exists_first_line_contact_prefix_in_halfPlane
      (gamma.subpath t 1) i a (by simpa using ht) (by simpa using hfinish)
  exact exists_line_excursion_of_contacts gamma i a (· <= a) t s u
    hs hsRange hsHalf hu huRange huHalf

/-- An excursion of the path from the line `{z i = a}` back to it, staying in `{z i ≥ a}`, as a
single path. Derived from `exists_upper_line_excursion` by concatenation. -/
lemma exists_upper_line_excursion_path
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : start i <= a)
    (hfinish : finish i <= a) (t : unitInterval)
    (ht : a <= gamma t i) :
    ∃ (lo hi : Fin 2 -> Real) (excursion : Path lo hi),
      lo i = a /\ hi i = a /\
      Set.range excursion <= Set.range gamma /\
      ∀ z : Fin 2 -> Real, z ∈ Set.range excursion -> a <= z i := by
  obtain ⟨lo, hi, lower, upper, hlo, hhi, hlowerRange, hupperRange,
    hlowerHalf, hupperHalf⟩ :=
      exists_upper_line_excursion gamma i a hstart hfinish t ht
  refine ⟨lo, hi, lower.trans upper, hlo, hhi, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hlowerRange hupperRange
  · intro z hz
    rw [Path.trans_range] at hz
    exact hz.elim (hlowerHalf z) (hupperHalf z)

/-- An excursion of the path from the line `{z i = a}` back to it, staying in `{z i ≤ a}`, as a
single path. -/
lemma exists_lower_line_excursion_path
    {start finish : Fin 2 -> Real} (gamma : Path start finish)
    (i : Fin 2) (a : Real) (hstart : a <= start i)
    (hfinish : a <= finish i) (t : unitInterval)
    (ht : gamma t i <= a) :
    ∃ (lo hi : Fin 2 -> Real) (excursion : Path lo hi),
      lo i = a /\ hi i = a /\
      Set.range excursion <= Set.range gamma /\
      ∀ z : Fin 2 -> Real, z ∈ Set.range excursion -> z i <= a := by
  obtain ⟨lo, hi, lower, upper, hlo, hhi, hlowerRange, hupperRange,
    hlowerHalf, hupperHalf⟩ :=
      exists_lower_line_excursion gamma i a hstart hfinish t ht
  refine ⟨lo, hi, lower.trans upper, hlo, hhi, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hlowerRange hupperRange
  · intro z hz
    rw [Path.trans_range] at hz
    exact hz.elim (hlowerHalf z) (hupperHalf z)

end StatMech.FK.PeriodicPlanar.ContinuousHalfPlaneCrosscut
