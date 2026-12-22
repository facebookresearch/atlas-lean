/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Piercing real intervals after uniform enlargement

A piercing set meets every member of the family. If the right endpoints are bounded below,
use their infimum as the first point. Any obstruction left strictly to its right can be
extended by prepending an actual interval, even if the infimum is not attained. If the
right endpoints are unbounded below, there are separated chains of every finite length.
-/

public section

open Set

namespace Real

variable {ι : Type*}

/-- **Piercing a family of enlarged intervals with a budget of points.**
There is a set of at most $k$ real points meeting every closed interval
$[l_i-r,u_i+r]$ in the indexed family. A single point may serve several intervals.

Source: defined here. -/
@[expose] def CanPierce (l u : ι → ℝ) (k : ℕ) (r : ℝ) : Prop :=
  ∃ C : Finset ℝ, C.card ≤ k ∧ ∀ i, ∃ c ∈ C, c ∈ Icc (l i - r) (u i + r)

private abbrev blocked (s : Set ι) (l u : ι → ℝ) (k : ℕ) :=
  ∃ f : Fin (k + 1) → ι, (∀ i, f i ∈ s) ∧ ∀ i j, i < j → u (f i) < l (f j)

private lemma greedy (l u : ι → ℝ) (k : ℕ) (s : Set ι) (hb : BddBelow (u '' s))
    (hn : ¬ blocked s l u k) :
    ∃ C : Finset ℝ, C.card ≤ k ∧ ∀ i ∈ s, ∃ c ∈ C, c ∈ Icc (l i) (u i) := by
  classical
  induction k generalizing s with
  | zero =>
    refine ⟨∅, by simp, fun i hi ↦ ?_⟩
    exact (hn ⟨fun _ ↦ i, fun _ ↦ hi, fun a b hab ↦ by omega⟩).elim
  | succ k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp⟩
    let c := sInf (u '' s)
    let T := {i | i ∈ s ∧ c < l i}
    have hsT : T ⊆ s := fun _ h ↦ h.1
    have hT : ¬ blocked T l u k := by
      rintro ⟨f, hf, hsep⟩
      obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (fun i ↦ l (f i)) Finset.univ_nonempty
      obtain ⟨_, ⟨a, ha, rfl⟩, hmin⟩ := exists_lt_of_csInf_lt (hs.image u) (hf j).2
      let g : Fin (k + 1 + 1) → ι := Fin.cons a f
      apply hn; refine ⟨g, Fin.cases ha (fun i ↦ (hf i).1), ?_⟩
      intro i; refine Fin.cases ?_ (fun i ↦ ?_) i
      · intro b; refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun b _ ↦ ?_) b
        exact hmin.trans_le (hj b (Finset.mem_univ _))
      · intro b; refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun b h ↦ ?_) b
        exact hsep i b (Fin.succ_lt_succ_iff.mp h)
    obtain ⟨C,hC,hcov⟩ := ih T (hb.mono (image_mono hsT)) hT
    refine ⟨insert c C, (Finset.card_insert_le ..).trans (Nat.add_le_add_right hC 1), ?_⟩
    intro i hi
    rcases le_or_gt (l i) c with h | h
    · exact ⟨c, Finset.mem_insert_self .., h, csInf_le hb ⟨i,hi,rfl⟩⟩
    · obtain ⟨z,hz,H⟩ := hcov i ⟨hi,h⟩
      exact ⟨z, Finset.mem_insert_of_mem hz, H⟩

private lemma unbounded_chain (l u : ι → ℝ) (r : ℝ) (hu : ¬ BddBelow (range u)) (k : ℕ) :
    ∃ f : Fin (k + 1) → ι, ∀ i j, i < j → u (f i) + 2*r < l (f j) := by
  classical
  have small (z : ℝ) : ∃ i, u i < z := by
    by_contra! h; exact hu ⟨z, fun _ ⟨i, hi⟩ ↦ hi ▸ h i⟩
  induction k with
  | zero => obtain ⟨i,_⟩ := small 0; exact ⟨fun _ ↦ i, fun a b hab ↦ by omega⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun i ↦ l (f i)) Finset.univ_nonempty
    obtain ⟨a,ha⟩ := small (l (f j) - 2*r)
    refine ⟨Fin.cons a f, ?_⟩
    intro i; refine Fin.cases ?_ (fun i ↦ ?_) i
    · intro b; refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun b _ ↦ ?_) b
      change u a + 2*r < l (f b); linarith only [ha, hj b (Finset.mem_univ _)]
    · intro b; refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim) (fun b h ↦ ?_) b
      exact hf i b (Fin.succ_lt_succ_iff.mp h)

/-- **Separated-chain test for piercing an arbitrary family of real intervals.**
At most $k$ real points can meet
every interval $[l_i-r,u_i+r]$ exactly when there is no list of $k+1$ indices such that
$u_{i_a}+2r<l_{i_b}$ whenever $a<b$. The family may be infinite, and the infimum of its
right endpoints need not be attained. Indices in the test may repeat; if the enlarged
intervals are nonempty, separation forces them to be distinct.

Source: proved here. -/
theorem canPierce_iff_no_separated_chain (l u : ι → ℝ) (k : ℕ) (r : ℝ) :
    CanPierce l u k r ↔ ¬ ∃ f : Fin (k + 1) → ι, ∀ i j, i < j → u (f i) + 2*r < l (f j) := by
  classical
  constructor
  · rintro ⟨C,hC,hcov⟩ ⟨f,hf⟩
    choose a ha hI using fun i ↦ hcov (f i)
    have hmono : StrictMono a := fun i j hij ↦ by
      have := hf i j hij; linarith [(hI i).2, (hI j).1]
    have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := C) a
      (fun i _ ↦ ha i) hmono.injective.injOn
    simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
  · intro hn
    have hu : BddBelow (range u) := by by_contra h; exact hn (unbounded_chain l u r h k)
    obtain ⟨b, hb⟩ := hu
    have H : BddBelow ((fun i ↦ u i + r) '' univ) :=
      ⟨b + r, fun _ ⟨i,_,hi⟩ ↦ hi ▸ add_le_add_left (hb (mem_range_self i)) r⟩
    obtain ⟨C,hC,hcov⟩ := greedy (fun i ↦ l i - r) (fun i ↦ u i + r) k univ H (by
      rintro ⟨f,_,hf⟩; exact hn ⟨f, fun i j hij ↦ by linarith only [hf i j hij]⟩)
    exact ⟨C, hC, fun i ↦ hcov i (mem_univ i)⟩

/-- **Local-to-global test for an interval piercing set with at most $k$ points.**
A single set of at most $k$ points meets every enlarged interval exactly when each list
of $k+1$ intervals can be met by at most $k$ points. The lists can include repeats, and
the local choices of points need not agree.

Source: proved here. -/
theorem canPierce_iff_subfamilies (l u : ι → ℝ) (k : ℕ) (r : ℝ) :
    CanPierce l u k r ↔ ∀ f : Fin (k + 1) → ι, CanPierce (l ∘ f) (u ∘ f) k r := by
  constructor
  · rintro ⟨C,hC,h⟩ f; exact ⟨C,hC,fun i ↦ h (f i)⟩
  · intro h; apply (canPierce_iff_no_separated_chain l u k r).mpr
    rintro ⟨f,hf⟩
    exact ((canPierce_iff_no_separated_chain (l ∘ f) (u ∘ f) k r).mp (h f)) ⟨id,hf⟩

private lemma raise_gap {k : ℕ} (f : Fin (k + 1) → ι) (l u : ι → ℝ) {t : ℝ}
    (ht : ∀ i j, i < j → t < l (f j) - u (f i)) :
    ∃ q, t < q ∧ ∀ i j, i < j → q ≤ l (f j) - u (f i) := by
  classical
  let S := Finset.univ.filter (fun ij : Fin (k + 1) × Fin (k + 1) ↦ ij.1 < ij.2)
  let d (ij : Fin (k + 1) × Fin (k + 1)) := l (f ij.2) - u (f ij.1)
  by_cases hs : S.Nonempty
  · obtain ⟨ij,hij,hmin⟩ := S.exists_min_image d hs
    exact ⟨d ij, ht _ _ (Finset.mem_filter.mp hij).2,
      fun i j h ↦ hmin (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  · exact ⟨t + 1, by linarith, fun i j h ↦
      (hs ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).elim⟩

/-- **Least uniform enlargement for piercing with a fixed number of points.**
Let $D$ consist of zero and the real numbers $q$ for which there is a list of $k+1$
indices satisfying $u_{i_a}+q\le l_{i_b}$ for all $a<b$. If $D$ is bounded above, the least
nonnegative enlargement allowing $k$ points to meet every interval is $\sup D/2$.
It is attained, even for an infinite family for which no chain realizes the supremal gap.

Source: proved here. -/
theorem isLeast_interval_piercing_radius (l u : ι → ℝ) (k : ℕ) :
    let D := insert (0 : ℝ) {q | ∃ f : Fin (k + 1) → ι,
      ∀ i j, i < j → q ≤ l (f j) - u (f i)}
    BddAbove D → IsLeast {r : ℝ | 0 ≤ r ∧ CanPierce l u k r} (sSup D / 2) := by
  intro D hD
  have hz : (0 : ℝ) ∈ D := Or.inl rfl
  have hpos := le_csSup hD hz
  constructor
  · refine ⟨by linarith, (canPierce_iff_no_separated_chain l u k _).mpr ?_⟩
    rintro ⟨f,hf⟩
    obtain ⟨q,hq,hh⟩ := raise_gap f l u (t := sSup D) (fun i j hij ↦ by linarith only [hf i j hij])
    exact (not_le_of_gt hq) (le_csSup hD (show q ∈ D from Or.inr ⟨f,hh⟩))
  · intro r hr
    have hn := (canPierce_iff_no_separated_chain l u k _).mp hr.2
    have hsup : sSup D ≤ 2*r := by
      apply csSup_le ⟨0,hz⟩; rintro q (rfl | ⟨f,hf⟩)
      · linarith [hr.1]
      · by_contra! h; exact hn ⟨f,fun i j hij ↦ by linarith only [hf i j hij, h]⟩
    linarith

end Real
