/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Convex interpolation through vertical bands

Each observation specifies an abscissa and an interval of allowed values. To find one
convex function through all the bands with slopes in a fixed interval, it suffices to
check pairs and triples of observations, even for infinite data. The construction takes
the supremum of affine functions touching the bottoms of the bands and lying below all tops.
-/

public section

open Set

namespace Real

/-- **Convex functions with a prescribed range of secant slopes.**
A real function on the entire line is convex, and for $s<t$ its secant slope
$(f(t)-f(s))/(t-s)$ belongs to $[m,M]$.

Source: proved here. -/
@[expose] def ConvexWithSlopes (m M : ℝ) (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ univ f ∧ ∀ s t : ℝ, s ≤ t → f t - f s ∈ Icc (m * (t - s)) (M * (t - s))

variable {ι : Type*} {x l u : ι → ℝ} {m M : ℝ}

private lemma pair_test {f : ℝ → ℝ} (hf : ConvexWithSlopes m M f) {i j : ι}
    (hi : f (x i) ∈ Icc (l i) (u i)) (hj : f (x j) ∈ Icc (l j) (u j)) (hij : x i ≤ x j) :
    l i + m * (x j - x i) ≤ u j ∧ l j ≤ u i + M * (x j - x i) := by
  have h := hf.2 _ _ hij
  constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, h.1, h.2]

private lemma triple_test {f : ℝ → ℝ} (hf : ConvexWithSlopes m M f) {i j k : ι}
    (hi : f (x i) ∈ Icc (l i) (u i)) (hj : f (x j) ∈ Icc (l j) (u j))
    (hk : f (x k) ∈ Icc (l k) (u k)) (hij : x i < x j) (hjk : x j < x k) :
    (x k - x i) * l j ≤ (x k - x j) * u i + (x j - x i) * u k := by
  exact (mul_le_mul_of_nonneg_left hj.1 (sub_nonneg.mpr (hij.trans hjk).le)).trans
    ((hf.1.secant_mono_aux1 (mem_univ _) (mem_univ _) hij hjk).trans
      (add_le_add (mul_le_mul_of_nonneg_left hi.2 (sub_nonneg.mpr hjk.le))
        (mul_le_mul_of_nonneg_left hk.2 (sub_nonneg.mpr hij.le))))

private lemma slope_at (hm : m ≤ M)
    (hp : ∀ i j, x i ≤ x j → l i + m * (x j - x i) ≤ u j ∧ l j ≤ u i + M * (x j - x i))
    (ht : ∀ i j k, x i < x j → x j < x k →
      (x k - x i) * l j ≤ (x k - x j) * u i + (x j - x i) * u k) (j : ι) :
    ∃ a ∈ Icc m M, ∀ i, l j + a * (x i - x j) ≤ u i := by
  let L := insert m {r : ℝ | ∃ i, x i < x j ∧ r = (l j - u i) / (x j - x i)}
  have hmL : m ∈ L := mem_insert ..
  have hu : M ∈ upperBounds L := by
    rintro r (rfl | ⟨i, hij, rfl⟩)
    · exact hm
    · apply (div_le_iff₀ (sub_pos.mpr hij)).mpr; linarith [(hp i j hij.le).2]
  have hL : BddAbove L := ⟨M, hu⟩
  refine ⟨sSup L, ⟨le_csSup hL hmL, csSup_le ⟨m, hmL⟩ hu⟩, fun i ↦ ?_⟩
  rcases lt_trichotomy (x i) (x j) with hij | hij | hji
  · have hs := le_csSup hL (show (l j - u i) / (x j - x i) ∈ L from
        Or.inr ⟨i, hij, rfl⟩)
    have H := (div_le_iff₀ (sub_pos.mpr hij)).mp hs
    linarith only [H]
  · simpa [hij] using (hp j i hij.ge).1
  · have hs : sSup L ≤ (u i - l j) / (x i - x j) := by
      apply csSup_le ⟨m, hmL⟩
      rintro r (rfl | ⟨k, hkj, rfl⟩)
      · apply (le_div_iff₀ (sub_pos.mpr hji)).mpr; linarith [(hp j i hji.le).1]
      · apply (div_le_div_iff₀ (sub_pos.mpr hkj) (sub_pos.mpr hji)).mpr
        linarith only [ht k j i hkj hji]
    linarith only [(le_div_iff₀ (sub_pos.mpr hji)).mp hs]

private lemma assemble [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc m M)
    (h : ∀ j i, l j + a j * (x i - x j) ≤ u i) :
    ∃ f, ConvexWithSlopes m M f ∧ ∀ i, f (x i) ∈ Icc (l i) (u i) := by
  let g (i : ι) (t : ℝ) := l i + a i * (t - x i)
  let F (t : ℝ) := ⨆ i, g i t
  obtain ⟨j⟩ := ‹Nonempty ι›
  have bounded (t : ℝ) : BddAbove (range (fun i ↦ g i t)) := by
    refine ⟨u j + max (m * (t - x j)) (M * (t - x j)), ?_⟩
    rintro _ ⟨i,rfl⟩
    have hs : a i * (t - x j) ≤ max (m * (t - x j)) (M * (t - x j)) := by
      rcases le_total t (x j) with ht | ht
      · exact (mul_le_mul_of_nonpos_right (ha i).1 (sub_nonpos.mpr ht)).trans (le_max_left ..)
      · exact (mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr ht)).trans (le_max_right ..)
    dsimp [g]; linarith only [hs, h i j]
  have below (i : ι) (t : ℝ) : g i t ≤ F t := le_ciSup (bounded t) i
  refine ⟨F, ⟨⟨convex_univ, ?_⟩, ?_⟩, ?_⟩
  · intro s _ t _ b c hb hc hbc
    simp only [smul_eq_mul]; apply ciSup_le; intro i
    calc g i (b * s + c * t) = b * g i s + c * g i t := by
          dsimp [g]; linear_combination (a i * x i - l i) * hbc
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (below i s) hb)
        (mul_le_mul_of_nonneg_left (below i t) hc)
  · intro s t hst
    have h₁ : F s ≤ F t - m * (t - s) := by
      apply ciSup_le; intro i
      have H := mul_le_mul_of_nonneg_right (ha i).1 (sub_nonneg.mpr hst)
      have K := below i t; dsimp only [g] at K ⊢; linarith only [H,K]
    have h₂ : F t ≤ F s + M * (t - s) := by
      apply ciSup_le; intro i
      have H := mul_le_mul_of_nonneg_right (ha i).2 (sub_nonneg.mpr hst)
      have K := below i s; dsimp only [g] at K ⊢; linarith only [H,K]
    exact ⟨by linarith, by linarith⟩
  · intro i
    exact ⟨by simpa [g] using below i (x i), ciSup_le (fun j ↦ h j i)⟩

/-- **Pair and chord tests for convex interpolation through vertical bands.**
Let a nonempty family prescribe $l_i\le f(x_i)\le u_i$, with no restriction on the number or
spacing of the abscissas. There is a globally convex $f$ with all secant slopes in $[m,M]$,
where $m\le M$, exactly under the following conditions:
* For $x_i\le x_j$, the intervals permit a rise between $m(x_j-x_i)$ and $M(x_j-x_i)$.
* For $x_i<x_j<x_k$, the bottom $l_j$ is no higher than the chord from $(x_i,u_i)$ to
  $(x_k,u_k)$ at $x_j$.
The pair condition includes repeated abscissas and single observations.

Source: proved here. -/
theorem exists_convex_band_fit_iff [Nonempty ι] (hm : m ≤ M) :
    (∃ f, ConvexWithSlopes m M f ∧ ∀ i, f (x i) ∈ Icc (l i) (u i)) ↔
    (∀ i j, x i ≤ x j → l i + m * (x j - x i) ≤ u j ∧ l j ≤ u i + M * (x j - x i)) ∧
    (∀ i j k, x i < x j → x j < x k →
      (x k - x i) * l j ≤ (x k - x j) * u i + (x j - x i) * u k) := by
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨fun i j ↦ pair_test hf (hv i) (hv j), fun i j k ↦ triple_test hf (hv i) (hv j) (hv k)⟩
  · rintro ⟨hp, ht⟩
    choose a ha h using slope_at hm hp ht
    exact assemble ha h

/-- **Three observations suffice to detect infeasible convex interpolation.**
Fix a nonempty family of vertical bands and slope limits $m\le M$. A global convex function
with secant slopes in $[m,M]$ meets every band if and only if any three observations admit
such a function. The three indices may coincide, and the function may depend on the triple.

Source: proved here. -/
theorem exists_convex_band_fit_iff_triples [Nonempty ι] (hm : m ≤ M) :
    (∃ f, ConvexWithSlopes m M f ∧ ∀ i, f (x i) ∈ Icc (l i) (u i)) ↔
    ∀ i j k, ∃ f, ConvexWithSlopes m M f ∧ f (x i) ∈ Icc (l i) (u i) ∧
      f (x j) ∈ Icc (l j) (u j) ∧ f (x k) ∈ Icc (l k) (u k) := by
  constructor
  · rintro ⟨f, hf, hv⟩ i j k; exact ⟨f, hf, hv i, hv j, hv k⟩
  · intro h; apply (exists_convex_band_fit_iff hm).mpr
    constructor
    · intro i j hij
      obtain ⟨f,hf,hi,hj,_⟩ := h i j j
      exact pair_test hf hi hj hij
    · intro i j k hij hjk
      obtain ⟨f,hf,hi,hj,hk⟩ := h i j k
      exact triple_test hf hi hj hk hij hjk

private abbrev deficits (x y : ι → ℝ) (m M : ℝ) : Set ℝ := insert 0
  ({d | ∃ i j, x i ≤ x j ∧
    (d = y i + m * (x j - x i) - y j ∨ d = y j - y i - M * (x j - x i))} ∪
   {d | ∃ i j k, x i < x j ∧ x j < x k ∧ d = y j -
     ((x k - x j) * y i + (x j - x i) * y k) / (x k - x i)})

private lemma uniform_fit [Nonempty ι] (hm : m ≤ M) (y : ι → ℝ) (r : ℝ) :
    (∃ f, ConvexWithSlopes m M f ∧ ∀ i, |f (x i) - y i| ≤ r) ↔
      2 * r ∈ upperBounds (deficits x y m M) := by
  have hab (v w : ℝ) : |v - w| ≤ r ↔ v ∈ Icc (w - r) (w + r) := by
    rw [abs_le, mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [hab, exists_convex_band_fit_iff hm]
  have chord (i j k : ι) (hij : x i < x j) (hjk : x j < x k) :
      (x k - x i) * (y j - r) ≤ (x k - x j) * (y i + r) + (x j - x i) * (y k + r) ↔
      y j - ((x k - x j) * y i + (x j - x i) * y k) / (x k - x i) ≤ 2 * r := by
    have hpos := sub_pos.mpr (hij.trans hjk)
    conv_rhs => rw [sub_le_comm, le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨hp, ht⟩ d (rfl | ⟨i,j,hij, rfl | rfl⟩ | ⟨i,j,k,hij,hjk,rfl⟩)
    · obtain ⟨i⟩ := ‹Nonempty ι›; have := (hp i i le_rfl).1; linarith
    · linarith [(hp i j hij).1]
    · linarith [(hp i j hij).2]
    · exact (chord i j k hij hjk).mp (ht i j k hij hjk)
  · intro h
    constructor
    · intro i j hij
      have h₁ := h (show y i + m * (x j - x i) - y j ∈ deficits x y m M from
        Or.inr (Or.inl ⟨i, j, hij, Or.inl rfl⟩))
      have h₂ := h (show y j - y i - M * (x j - x i) ∈ deficits x y m M from
        Or.inr (Or.inl ⟨i, j, hij, Or.inr rfl⟩))
      constructor <;> linarith only [h₁, h₂]
    · intro i j k hij hjk
      exact (chord i j k hij hjk).mpr (h (Or.inr (Or.inr ⟨i,j,k,hij,hjk,rfl⟩)))

/-- **Least uniform error for convex approximation with prescribed slope limits.**
Given nonempty data $(x_i,y_i)$ and $m\le M$, form a set of violations containing zero.
For $x_i\le x_j$, include $y_i+m(x_j-x_i)-y_j$ and $y_j-y_i-M(x_j-x_i)$.
For $x_i<x_j<x_k$, include the signed height of $y_j$ above the chord joining the two
outer observations. If these violations are bounded above, the least achievable uniform
error over convex functions on the line with secant slopes in $[m,M]$ is half their
supremum. A fit at that error exists even if no observation realizes the supremum.

Source: proved here. -/
theorem isLeast_convex_uniform_error [Nonempty ι] (hm : m ≤ M) (x y : ι → ℝ) :
    let D := insert (0 : ℝ)
      ({d | ∃ i j, x i ≤ x j ∧
        (d = y i + m * (x j - x i) - y j ∨ d = y j - y i - M * (x j - x i))} ∪
       {d | ∃ i j k, x i < x j ∧ x j < x k ∧ d = y j -
         ((x k - x j) * y i + (x j - x i) * y k) / (x k - x i)})
    BddAbove D → IsLeast {r | ∃ f, ConvexWithSlopes m M f ∧ ∀ i, |f (x i) - y i| ≤ r}
      (sSup D / 2) := by
  intro D hD
  constructor
  · apply (uniform_fit hm y _).mpr
    intro d hd; have h : d ≤ sSup D := le_csSup hD hd; linarith
  · intro r hr
    have h := (uniform_fit hm y r).mp hr
    have H : sSup D ≤ 2 * r := csSup_le ⟨0, Or.inl rfl⟩ (fun _ hd ↦ h hd)
    linarith

end Real
