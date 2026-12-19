/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-!
# Prescribing limit superiors on overlapping index sets

A finite union can cover a window after finitely many exceptions. The limit superior there
cannot exceed the largest of those on the covering windows. These inequalities are also
sufficient: assign to each index the smallest upper bound among its active windows (zero
if none). This gives a bounded real sequence without any assumption on window densities.
-/

public section

open Set Filter Finset

namespace Real

variable {ι : Type*}

/-- **Covering one index window up to finitely many exceptions.**
The windows indexed by a finite set $J$ almost cover window $i$ if every sufficiently
large index in $W_i$ belongs to some $W_j$ with $j\in J$.

Source: defined here. -/
@[expose] def WindowAlmostCover {α : Type*} (W : α → Set ℕ) (i : α) (J : Finset α) : Prop :=
  ∀ᶠ n in atTop, n ∈ W i → ∃ j ∈ J, n ∈ W j

private abbrev win (s : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 s
private noncomputable abbrev score (x : ℕ → ℝ) (s : Set ℕ) := limsup x (win s)
private abbrev bounded (x : ℕ → ℝ) := ∃ B : ℝ, ∀ n, |x n| ≤ B

private lemma freq {s : Set ℕ} (hs : s.Infinite) : ∃ᶠ n : ℕ in atTop, n ∈ s :=
  Nat.frequently_atTop_iff_infinite.mpr hs

private lemma above {x : ℕ → ℝ} (hx : bounded x) (s : Set ℕ) :
    IsBoundedUnder (· ≤ ·) (win s) x := by
  obtain ⟨B,hB⟩ := hx
  exact isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fun n ↦ (le_abs_self _).trans (hB n)))

private lemma below {x : ℕ → ℝ} (hx : bounded x) {s : Set ℕ} (hs : s.Infinite) :
    IsCoboundedUnder (· ≤ ·) (win s) x := by
  let _ : (win s).NeBot := frequently_mem_iff_neBot.mp (freq hs)
  obtain ⟨B,hB⟩ := hx
  exact isCoboundedUnder_le_of_le _ (fun n ↦ (abs_le.mp (hB n)).1)

private lemma cover_bound {W : ι → Set ℕ} (hW : ∀ i, (W i).Infinite) {x : ℕ → ℝ}
    (hx : bounded x) {i : ι} {J : Finset ι} (hJ : J.Nonempty) (hc : WindowAlmostCover W i J) :
    score x (W i) ≤ J.sup' hJ (fun j ↦ score x (W j)) := by
  apply (limsup_le_iff (below hx (hW i)) (above hx _)).mpr; intro t ht
  have H (j : ι) (hj : j ∈ J) : ∀ᶠ n in atTop, n ∈ W j → x n < t := by
    apply eventually_inf_principal.mp
    exact eventually_lt_of_limsup_lt ((le_sup' _ hj).trans_lt ht) (above hx _)
  apply eventually_inf_principal.mpr
  filter_upwards [J.eventually_all.mpr H, hc] with n hn hcov
  intro hni; obtain ⟨j,hj,hWj⟩ := hcov hni; exact hn j hj hWj

private lemma uncovered [Finite ι] {W : ι → Set ℕ} {l u : ι → ℝ} (hW : ∀ i, (W i).Infinite)
    (H : ∀ i (J : Finset ι) (hJ : J.Nonempty), WindowAlmostCover W i J → l i ≤ J.sup' hJ u)
    (i : ι) :
    ∃ᶠ n : ℕ in atTop, n ∈ W i ∧ ∀ j, n ∈ W j → l i ≤ u j := by
  classical
  let _ := Fintype.ofFinite ι
  let J := Finset.univ.filter (fun j ↦ u j < l i)
  by_contra h
  have hc : WindowAlmostCover W i J := by
    filter_upwards [not_frequently.mp h] with n hn
    intro hni; by_contra! hh; apply hn
    refine ⟨hni, fun j hj ↦ ?_⟩; by_contra! hbad
    exact hh j (mem_filter.mpr ⟨mem_univ _,hbad⟩) hj
  obtain ⟨n,hn,hcov⟩ := ((freq (hW i)).and_eventually hc).exists
  obtain ⟨j,hj,_⟩ := hcov hn
  have hne : J.Nonempty := ⟨j,hj⟩
  obtain ⟨k,hk,he⟩ := J.exists_mem_eq_sup' hne u
  exact (mem_filter.mp hk).2.not_ge ((H i J hne hc).trans_eq he)

/-- **Almost-cover criterion for prescribing bands of window limit superiors.**
Let $W_i$ be a finite family of infinite sets of natural numbers. Write $L_i(x)$ for
the limit superior of a sequence along $W_i$. A bounded real sequence with
$l_i\le L_i(x)\le u_i$ for all $i$ exists exactly when every nonempty subfamily $J$
almost covering $W_i$ satisfies $l_i\le\max_{j\in J}u_j$.

Source: proved here. -/
theorem exists_window_limsup_in_bands_iff [Finite ι] (W : ι → Set ℕ) (hW : ∀ i, (W i).Infinite)
    (l u : ι → ℝ) : (∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
      ∀ i, limsup x (atTop ⊓ 𝓟 (W i)) ∈ Icc (l i) (u i)) ↔
    ∀ i (J : Finset ι) (hJ : J.Nonempty), WindowAlmostCover W i J → l i ≤ J.sup' hJ u := by
  classical
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨x,hx,hs⟩ i J hJ hc
    exact (hs i).1.trans ((cover_bound hW hx hJ hc).trans (J.sup'_le _ _ (fun j hj ↦
      (hs j).2.trans (le_sup' u hj))))
  · intro H
    let S (n : ℕ) := Finset.univ.filter (fun i ↦ n ∈ W i)
    let x (n : ℕ) := if h : (S n).Nonempty then (S n).inf' h u else 0
    have hB : bounded x := by
      obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i ↦ |u i|)
      refine ⟨max 0 B, fun n ↦ ?_⟩; dsimp only [x]; split_ifs with h
      · obtain ⟨j,_,hj⟩ := (S n).exists_mem_eq_inf' h u
        rw [hj]; exact (hB (mem_range_self j)).trans (le_max_right ..)
      · simp
    refine ⟨x,hB,fun i ↦ ⟨?_, ?_⟩⟩
    · apply le_limsup_of_frequently_le _ (above hB _)
      apply frequently_inf_principal.mpr
      apply (uncovered hW H i).mono; rintro n ⟨hi,hh⟩
      have hne : (S n).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      exact ⟨hi,by simpa [x,hne] using (S n).le_inf' hne u (fun j hj ↦ hh j (mem_filter.mp hj).2)⟩
    · apply limsup_le_of_le (below hB (hW i))
      apply eventually_inf_principal.mpr; apply Eventually.of_forall; intro n hi
      have hmem : i ∈ S n := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp only [x, dite_eq_left (show (S n).Nonempty from ⟨i,hmem⟩)]
      exact (S n).inf'_le u hmem

private lemma shifted_sup (u : ι → ℝ) (J : Finset ι) (hJ : J.Nonempty) (r : ℝ) :
    J.sup' hJ (fun i ↦ u i + r) = J.sup' hJ u + r := by
  obtain ⟨j,hj,he⟩ := J.exists_mem_eq_sup' hJ u
  exact le_antisymm (J.sup'_le _ _ (fun k hk ↦ add_le_add_left (le_sup' u hk) _))
    (he ▸ le_sup' (fun k ↦ u k + r) hj)

/-- **Least uniform error for fitting prescribed window limit superiors.**
For a finite family of infinite index windows, let $y_i$ be the desired limit superiors.
For each nonempty subfamily $J$ almost covering $W_i$, take the violation
$y_i-\max_{j\in J}y_j$. The least uniform error over bounded real sequences is half the
supremum of these violations together with zero. A sequence attains this error.

Source: proved here. -/
theorem isLeast_window_limsup_error [Finite ι] (W : ι → Set ℕ) (hW : ∀ i, (W i).Infinite)
    (y : ι → ℝ) :
    let D := insert (0 : ℝ) {d | ∃ (i : ι) (J : Finset ι) (hJ : J.Nonempty),
      WindowAlmostCover W i J ∧ d = y i - J.sup' hJ y}
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
      ∀ i, |limsup x (atTop ⊓ 𝓟 (W i)) - y i| ≤ r} (sSup D / 2) := by
  intro D
  have hz : (0 : ℝ) ∈ D := Or.inl rfl
  have hD : BddAbove D := by
    apply ((finite_range (fun ij : ι × ι ↦ y ij.1 - y ij.2)).insert 0).bddAbove.mono
    rintro d (rfl | ⟨i,J,hJ,_,rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨j,_,he⟩ := J.exists_mem_eq_sup' hJ y; exact Or.inr ⟨(i,j), by rw [he]⟩
  have he (a b r : ℝ) : |a-b| ≤ r ↔ a ∈ Icc (b-r) (b+r) := by
    rw [abs_le, Set.mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [he, exists_window_limsup_in_bands_iff W hW]
  constructor
  · refine ⟨by linarith [le_csSup hD hz], fun i J hJ hc ↦ ?_⟩
    rw [shifted_sup]
    have hd : y i - J.sup' hJ y ∈ D := Or.inr ⟨i,J,hJ,hc,rfl⟩
    linarith [le_csSup hD hd]
  · rintro r ⟨hr,H⟩
    have hv : sSup D ≤ 2*r := by
      apply csSup_le ⟨0,hz⟩; rintro d (rfl | ⟨i,J,hJ,hc,rfl⟩)
      · linarith
      · have hi := H i J hJ hc; rw [shifted_sup] at hi; linarith
    linarith

/-- **Independent prescription requires infinitely many private indices in every window.**
For a finite family of infinite index windows, every real vector occurs as the window
limit superiors of some bounded sequence if and only if each window contains infinitely
many indices belonging to none of the others.

Source: proved here. -/
theorem all_window_limsup_profiles_iff [Finite ι] (W : ι → Set ℕ) (hW : ∀ i, (W i).Infinite) :
    (∀ y : ι → ℝ, ∃ x : ℕ → ℝ, (∃ B : ℝ, ∀ n, |x n| ≤ B) ∧
      ∀ i, limsup x (atTop ⊓ 𝓟 (W i)) = y i) ↔
    ∀ i, {n ∈ W i | ∀ j, j ≠ i → n ∉ W j}.Infinite := by
  classical
  constructor
  · intro H i
    let y (j : ι) : ℝ := if j = i then 1 else 0
    obtain ⟨x,hx,h⟩ := H y
    have hc := (exists_window_limsup_in_bands_iff W hW y y).mp
      ⟨x,hx,fun j ↦ by simp [h j]⟩
    apply Nat.frequently_atTop_iff_infinite.mp
    apply (uncovered hW hc i).mono; rintro n ⟨hi,hs⟩
    refine ⟨hi,fun j hj hn ↦ ?_⟩
    have hj' : (1 : ℝ) ≤ 0 := by simpa [y,hj] using hs j hn
    exact (not_le_of_gt zero_lt_one) hj'
  · intro H y
    have H' (i : ι) (J : Finset ι) (hJ : J.Nonempty) (hc : WindowAlmostCover W i J) : i ∈ J := by
      obtain ⟨n,⟨hi,hp⟩,hn⟩ := ((freq (H i)).and_eventually hc).exists
      obtain ⟨j,hj,hjn⟩ := hn hi
      have : j = i := by by_contra h; exact hp j h hjn
      exact this ▸ hj
    obtain ⟨x,hx,h⟩ := (exists_window_limsup_in_bands_iff W hW y y).mpr
      (fun i J hJ hc ↦ le_sup' y (H' i J hJ hc))
    exact ⟨x,hx,fun i ↦ le_antisymm (h i).2 (h i).1⟩

end Real
