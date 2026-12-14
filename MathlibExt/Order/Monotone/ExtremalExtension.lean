/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Monotone.Extension
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monotone extensions and forced constant intervals

Mathlib’s `MonotoneOn.exists_monotone_extension` gives a nondecreasing extension to the whole
line for bounded nondecreasing real data on a subset. Here we identify the least extension within
given constant bounds and show how a forced plateau can prevent a strictly increasing extension.
-/

public section

open Set

namespace Real

/-- **Least bounded nondecreasing extension.** Suppose $L\le U$ and $f$ is a real function
nondecreasing on $S\subseteq\mathbb R$ with $L\le f(y)\le U$ on $S$. Among nondecreasing
functions $G:\mathbb R\to[L,U]$ agreeing with $f$ on $S$, the pointwise least is given by
$G(x)=\sup(\{L\}\cup\{f(y):y\in S,\ y\le x\})$. This includes $S=\varnothing$, when the
formula gives the constant $L$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.6,
Exercise 3.6.10(a) (posed as an exercise), p. 153, asks for a nondecreasing extension to
$\mathbb R$ of bounded nondecreasing data on $S$. The least extension with prescribed bounds is
derived here. -/
theorem isLeast_bounded_monotone_extension {S : Set ℝ} {f : ℝ → ℝ} {L U : ℝ} (hLU : L ≤ U)
    (hf : MonotoneOn f S) (hb : ∀ x ∈ S, f x ∈ Icc L U) :
    IsLeast {g : ℝ → ℝ | Monotone g ∧ EqOn g f S ∧ ∀ x, g x ∈ Icc L U}
      (fun x => sSup (insert L (f '' (S ∩ Iic x)))) := by
  let T (x : ℝ) := insert L (f '' (S ∩ Iic x))
  have hne (x) : (T x).Nonempty := insert_nonempty _ _
  have hu (x) : U ∈ upperBounds (T x) := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨y, hy, rfl⟩
    · exact hLU
    · exact (hb y hy.1).2
  have hbd (x) : BddAbove (T x) := ⟨U, hu x⟩
  constructor
  · refine ⟨fun x y hxy => csSup_le (hne x) (fun z hz => le_csSup (hbd y) ?_), ?_, ?_⟩
    · exact insert_subset_insert
        (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy))) hz
    · intro x hx
      apply le_antisymm (csSup_le (hne x) ?_) (le_csSup (hbd x) (mem_insert_of_mem _ ?_))
      · intro z hz
        rcases mem_insert_iff.mp hz with rfl | ⟨y, hy, rfl⟩
        · exact (hb x hx).1
        · exact hf hy.1 hx hy.2
      · exact ⟨x, ⟨hx, le_rfl⟩, rfl⟩
    · exact fun x => ⟨le_csSup (hbd x) (mem_insert _ _), csSup_le (hne x) (hu x)⟩
  · rintro g ⟨hg, heq, hgB⟩ x
    apply csSup_le (hne x)
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨y, hy, rfl⟩
    · exact (hgB x).1
    · rw [← heq hy.1]
      exact hg hy.2

/-- **A plateau forced in every monotone extension.** Let $f:\mathbb R\to\mathbb R$,
$S\subseteq\mathbb R$, $a\in S$ and $b\in\mathbb R$. Suppose that for every $\varepsilon>0$
there is $y\in S$ with $y\ge b$ and
$f(y)<f(a)+\varepsilon$. Then every nondecreasing $g:\mathbb R\to\mathbb R$ agreeing with $f$
on $S$ equals $f(a)$ everywhere on $[a,b]$ (an empty interval if $b<a$).

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.6,
Exercise 3.6.10(b) (posed as an exercise), p. 153, asks for an example ruling out strict
extension; this sufficient condition for a plateau is derived here. -/
theorem monotone_extension_eqOn_plateau {S : Set ℝ} {f g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S)
    (hgap : ∀ ε > 0, ∃ y ∈ S, b ≤ y ∧ f y < f a + ε) (hg : Monotone g) (heq : EqOn g f S) :
    EqOn g (fun _ => f a) (Icc a b) := by
  intro x hx
  apply le_antisymm _ ((heq ha) ▸ hg hx.1)
  by_contra! hlt
  obtain ⟨y, hy, hby, hylt⟩ := hgap (g x - f a) (sub_pos.mpr hlt)
  have hxy := hg (hx.2.trans hby)
  rw [heq hy] at hxy
  linarith

/-- **Bounded strictly increasing data without a strictly increasing extension.** There exist
$S\subseteq\mathbb R$ and a real function $f$ strictly increasing on $S$ with bounded image
$f(S)$, having a nondecreasing extension to $\mathbb R$ but no strictly increasing extension to
$\mathbb R$.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §3.6, Exercise 3.6.10(b), p. 153. -/
theorem exists_strictMonoOn_bounded_no_strictMono_extension :
    ∃ (S : Set ℝ) (f : ℝ → ℝ), StrictMonoOn f S ∧ BddBelow (f '' S) ∧ BddAbove (f '' S) ∧
      (∃ g, Monotone g ∧ EqOn g f S) ∧ ¬ ∃ g, StrictMono g ∧ EqOn g f S := by
  let S : Set ℝ := insert (-1) (Ioo 0 1)
  let f (x : ℝ) := max x 0
  have hfneg : f (-1) = 0 := by norm_num [f]
  have hfpos {x : ℝ} (hx : x ∈ Ioo 0 1) : f x = x := max_eq_left hx.1.le
  have hS : ∀ y ∈ S, f y < 1 := by
    rintro y (rfl | hy)
    · rw [hfneg]; norm_num
    · rw [hfpos hy]; exact hy.2
  refine ⟨S, f, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨f, fun _ _ h => max_le_max_right 0 h, fun _ _ => rfl⟩, ?_⟩
  · rintro x (rfl | hx) y (rfl | hy) hxy
    · exact hxy.false.elim
    · rw [hfneg, hfpos hy]; exact hy.1
    · linarith [hx.1]
    · simpa only [hfpos hx, hfpos hy] using hxy
  · rintro _ ⟨y, -, rfl⟩; exact le_max_right _ _
  · rintro _ ⟨y, hy, rfl⟩; exact (hS y hy).le
  · rintro ⟨g, hg, heq⟩
    have flat := monotone_extension_eqOn_plateau (a := (-1 : ℝ)) (b := 0)
      (mem_insert _ _) (f := f) (S := S) (g := g) (hg := hg.monotone) (heq := heq)
    have hgap (ε : ℝ) (hε : 0 < ε) : ∃ y ∈ S, 0 ≤ y ∧ f y < f (-1) + ε := by
      obtain ⟨y, hy, hyt⟩ := exists_between (lt_min zero_lt_one hε)
      have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨hy, hyt.trans_le (min_le_left ..)⟩
      refine ⟨y, mem_insert_of_mem _ hyI, hy.le, ?_⟩
      simpa only [hfpos hyI, hfneg, zero_add] using hyt.trans_le (min_le_right 1 ε)
    have h0 := flat hgap (show (0 : ℝ) ∈ Icc (-1) 0 by norm_num)
    have hstrict := hg (by norm_num : (-1 : ℝ) < 0)
    rw [heq (mem_insert (-1) (Ioo 0 1)), h0] at hstrict
    exact hstrict.false

end Real
