/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Rigid alignment of labeled configurations on the real line

Translating a configuration fits one collection of offsets; reflecting and translating fits
another. For each pair the distance distortion bounds the difference of at least one of these
offsets. A common orientation need not work at the pairwise scale, but loss of a factor
$3/2$ in position error suffices, and on an unbounded configuration there is no such loss.
-/

public section

open Set

namespace Real

variable {ι : Type*}

/-- **Aligning two labeled real configurations by one rigid motion.**
There is a translation $x\mapsto x+t$ or a reflected translation $x\mapsto t-x$ that
puts every labeled position $x_i$ within distance $r$ of its partner $y_i$.

Source: defined here. -/
@[expose] def HasLineAlignment (x y : ι → ℝ) (r : ℝ) : Prop :=
  (∃ t : ℝ, ∀ i, |(y i - x i) - t| ≤ r) ∨ ∃ t : ℝ, ∀ i, |(y i + x i) - t| ≤ r

private abbrev span (p : ι → ℝ) (s : ℝ) := ∀ i j, |p i - p j| ≤ s

private lemma center (p : ι → ℝ) (r : ℝ) : (∃ t, ∀ i, |p i - t| ≤ r) ↔ span p (2*r) := by
  constructor
  · rintro ⟨t,ht⟩ i j; have H := abs_sub_le (p i) t (p j); rw [abs_sub_comm t (p j)] at H
    linarith only [H, ht i, ht j]
  · intro H; cases isEmpty_or_nonempty ι with
    | inl h => exact ⟨0,fun i ↦ isEmptyElim i⟩
    | inr h =>
      obtain ⟨o⟩ := h
      have hh (i j) : p j ≤ p i + 2*r := by linarith only [(abs_le.mp (H j i)).2]
      have hb : BddAbove (range p) := ⟨p o + 2*r, fun _ ⟨j,e⟩ ↦ e ▸ hh o j⟩
      refine ⟨(⨆ j, p j) - r, fun i ↦ abs_le.mpr ⟨?_,?_⟩⟩
      · have : Nonempty ι := ⟨o⟩; linarith only [ciSup_le (hh i)]
      · linarith only [le_ciSup hb i]

private abbrev p (x y : ι → ℝ) (i : ι) := y i - x i
private abbrev q (x y : ι → ℝ) (i : ι) := y i + x i

/-- **Four-label test for rigid alignment at a prescribed tolerance.**
Two labeled configurations on the line admit a common rigid motion with errors at most
$r$ if and only if every tuple of four labels admits such a motion. Both the orientation
and translation used on a tuple may depend on that tuple; labels may repeat.

Source: proved here. -/
theorem hasLineAlignment_iff_four (x y : ι → ℝ) (r : ℝ) :
    HasLineAlignment x y r ↔ ∀ v : Fin 4 → ι, HasLineAlignment (x ∘ v) (y ∘ v) r := by
  constructor
  · rintro (⟨t,H⟩ | ⟨t,H⟩) v
    · exact Or.inl ⟨t,fun i ↦ H (v i)⟩
    · exact Or.inr ⟨t,fun i ↦ H (v i)⟩
  · intro H; unfold HasLineAlignment; rw [center, center]
    by_contra! hh
    obtain ⟨i,j,hij⟩ := not_forall.mp hh.1 |>.imp fun i h ↦ not_forall.mp h
    obtain ⟨k,l,hkl⟩ := not_forall.mp hh.2 |>.imp fun k h ↦ not_forall.mp h
    let v : Fin 4 → ι := ![i,j,k,l]
    rcases H v with h | h
    · exact hij ((center _ r).mp h 0 1)
    · exact hkl ((center _ r).mp h 2 3)

private lemma either_offset {x y : ι → ℝ} {D : ℝ}
    (h : ∀ i j, abs (|y i - y j| - |x i - x j|) ≤ D) (i j : ι) :
    |p x y i - p x y j| ≤ D ∨ |q x y i - q x y j| ≤ D := by
  have H := h i j; dsimp only [p,q]; rw [abs_le] at H
  rcases le_total (y i) (y j) with hy | hy <;> rcases le_total (x i) (x j) with hx | hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr hx)] at H
    exact Or.inl (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx)] at H
    exact Or.inr (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonpos (sub_nonpos.mpr hx)] at H
    exact Or.inr (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr hx)] at H
    exact Or.inl (abs_le.mpr ⟨by linarith,by linarith⟩)

private lemma dichotomy {p q : ι → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i j, |p i - p j| ≤ D ∨ |q i - q j| ≤ D) : span p (3*D) ∨ span q (3*D) := by
  by_cases H : span p (2*D)
  · exact Or.inl fun i j ↦ (H i j).trans (by linarith)
  right; change ¬ ∀ i j, |p i - p j| ≤ 2*D at H; push Not at H
  obtain ⟨a,b,hab⟩ := H
  have hq := (h a b).resolve_left (by linarith)
  have near (i : ι) : |q i - q a| ≤ D ∨ |q i - q b| ≤ D := by
    rcases h i a with H | H
    · right; apply (h i b).resolve_left; intro H'
      have ht := abs_sub_le (p a) (p i) (p b); rw [abs_sub_comm (p a) (p i)] at ht; linarith
    · exact Or.inl H
  intro i j; have chain (u v : ι) (hi : |q i - q u| ≤ D) (hu : |q u - q v| ≤ D)
      (hj : |q j - q v| ≤ D) : |q i - q j| ≤ 3*D := by
    rw [abs_sub_comm (q j) (q v)] at hj
    linarith only [abs_sub_le (q i) (q u) (q j), abs_sub_le (q u) (q v) (q j), hi, hu, hj]
  rcases near i with hi | hi <;> rcases near j with hj | hj
  · exact chain a a hi (by simpa using hd) hj
  · exact chain a b hi hq hj
  · exact chain b a hi (abs_sub_comm (q b) (q a) ▸ hq) hj
  · exact chain b b hi (by simpa using hd) hj

/-- **A rigid motion aligns line configurations within three halves of the distortion.**
For any two real configurations on the same labels, suppose corresponding pair distances
differ by at most $D\ge0$. One translation or reflected translation then puts all
corresponding positions within $3D/2$ of one another, with no finiteness hypothesis.

Source: proved here. -/
theorem hasLineAlignment_of_pair_distortion (x y : ι → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i j, abs (|y i - y j| - |x i - x j|) ≤ D) : HasLineAlignment x y (3*D/2) := by
  unfold HasLineAlignment; rw [center,center,show 2*(3*D/2) = 3*D by ring]
  exact dichotomy hd (either_offset h)

private lemma other_span {p q : ι → ℝ} {D : ℝ} (hp : ¬ BddAbove (range fun i ↦ |p i|))
    (h : ∀ i j, |p i - p j| ≤ D ∨ |q i - q j| ≤ D) : span q (2*D) := by
  intro i j; obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_bddAbove_iff.mp hp (max |p i| |p j| + D)
  have H (v : ι) (hv : |p v| ≤ max |p i| |p j|) : |q k - q v| ≤ D := by
    apply (h k v).resolve_left
    linarith only [abs_sub_abs_le_abs_sub (p k) (p v), hk, hv]
  have hi := H i (le_max_left ..); have hj := H j (le_max_right ..)
  rw [abs_sub_comm (q k) (q i)] at hi; linarith only [hi,hj,abs_sub_le (q i) (q k) (q j)]

/-- **On an unbounded line configuration the distortion itself suffices for alignment.**
If the magnitudes of the original positions are unbounded and all corresponding pair
distances differ by at most $D$, one rigid motion aligns every labeled position within
$D$. No assumption that either configuration fills the line is needed.

Source: proved here. -/
theorem hasLineAlignment_of_unbounded_configuration (x y : ι → ℝ) {D : ℝ}
    (hx : ¬ BddAbove (range fun i ↦ |x i|)) (h : ∀ i j, abs (|y i - y j| - |x i - x j|) ≤ D) :
    HasLineAlignment x y D := by
  unfold HasLineAlignment; rw [center,center]
  by_cases hp : BddAbove (range fun i ↦ |p x y i|)
  · left; apply other_span (p := q x y) _ (fun i j ↦ (either_offset h i j).symm)
    rintro ⟨A,hA⟩; obtain ⟨B,hB⟩ := hp; apply hx; refine ⟨(A+B)/2,?_⟩
    rintro _ ⟨i,rfl⟩; have he : q x y i - p x y i = 2*x i := by dsimp [p,q]; ring
    have H := abs_sub (q x y i) (p x y i); rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at H
    linarith only [H, hA (mem_range_self i), hB (mem_range_self i)]
  · exact Or.inr (other_span hp (either_offset h))

/-- **Four points attain the three-halves distortion bound and defeat every triple test.**
There are two four-label configurations with pairwise distance distortion at most two
and least alignment error three. Nevertheless, on every triple of labels one can align
the positions within two. Thus the constant $3/2$ and the four-label test are both sharp.

Source: proved here. -/
theorem exists_four_label_alignment_obstruction :
    ∃ x y : Fin 4 → ℝ, (∀ i j, abs (|y i - y j| - |x i - x j|) ≤ 2) ∧
      IsLeast {r | HasLineAlignment x y r} 3 ∧
      ∀ v : Fin 3 → Fin 4, HasLineAlignment (x ∘ v) (y ∘ v) 2 := by
  let x : Fin 4 → ℝ := ![1,-1,-2,2]
  let y : Fin 4 → ℝ := ![1,5,2,4]
  have hd (i j : Fin 4) : abs (|y i - y j| - |x i - x j|) ≤ 2 := by
    fin_cases i <;> fin_cases j <;> norm_num [x,y]
  refine ⟨x,y,hd,⟨?_,?_⟩,?_⟩
  · change HasLineAlignment x y 3
    simpa only [show 3*(2:ℝ)/2 = 3 by norm_num] using
      hasLineAlignment_of_pair_distortion x y (by norm_num) hd
  · rintro r (h | h)
    · have H := (center _ r).mp h 0 1; norm_num [x,y] at H; linarith
    · have H := (center _ r).mp h 2 3; norm_num [x,y] at H; linarith
  · intro v
    have hn : ¬ Function.Surjective v := fun h ↦ by simpa using Fintype.card_le_of_surjective v h
    change ¬ ∀ i, ∃ k, v k = i at hn; push Not at hn; obtain ⟨m,hm⟩ := hn
    fin_cases m
    · left; refine ⟨4, fun k ↦ ?_⟩; have h := hm k
      dsimp [Function.comp_apply]; generalize v k = a at h ⊢; fin_cases a <;> norm_num [x,y] at *
    · left; refine ⟨2, fun k ↦ ?_⟩; have h := hm k
      dsimp [Function.comp_apply]; generalize v k = a at h ⊢; fin_cases a <;> norm_num [x,y] at *
    · right; refine ⟨4, fun k ↦ ?_⟩; have h := hm k
      dsimp [Function.comp_apply]; generalize v k = a at h ⊢; fin_cases a <;> norm_num [x,y] at *
    · right; refine ⟨2, fun k ↦ ?_⟩; have h := hm k
      dsimp [Function.comp_apply]; generalize v k = a at h ⊢; fin_cases a <;> norm_num [x,y] at *

end Real
