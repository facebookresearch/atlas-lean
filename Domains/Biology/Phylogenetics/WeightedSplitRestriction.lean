/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Positivity

/-!
# Weighted unrooted splits with pendant lengths

Each unoriented split occurs twice in the coordinate vector, once for each side, with the same
length. Empty sides and incompatible positive splits are excluded. In contrast to an internal-edge
space, singleton sides are retained: this distinction matters for small trees and restrictions.

Sources: L. J. Billera, S. P. Holmes and K. Vogtmann, *Geometry of the space of phylogenetic
trees*, Adv. Appl. Math. 27 (2001), §§2–4, doi:10.1006/aama.2001.0759; V. Dinh and L. S. T. Ho,
*Convergence of maximum likelihood supertree reconstruction*, AIMS Mathematics 6 (2021), §2,
doi:10.3934/math.2021513 (unrooted convention with pendant lengths).
-/

@[expose] public section

namespace Phylogenetics.Supertree

open Finset Cslib.Bioinformatics.Phylogenetics.Splits

/-- The split lengths of an unrooted weighted tree: a nonnegative coordinate for each side,
invariant under complementation, zero at the empty side, with compatible positive splits.
Hypotheses: the taxon type `X` is finite and has decidable equality. Pendant edges are included.
Sources: Billera, Holmes and Vogtmann (2001), §§2–4; Dinh and Ho (2021), §2. -/
abbrev SplitTree (X : Type) [Fintype X] [DecidableEq X] :=
  {w : Finset X → ℝ // (∀ A, 0 ≤ w A) ∧ w ∅ = 0 ∧ (∀ A, w Aᶜ = w A) ∧
    ∀ A B, 0 < w A → 0 < w B → Compatible A B}

namespace SplitTree

/-- Trace a split side by intersecting it with the retained leaves.
Hypotheses: a finite subset `L` and split side `A` on decidable labels.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
def traceSide {X : Type} [DecidableEq X] (L A : Finset X) : Finset L :=
  univ.filter fun i : L => i.val ∈ A

private lemma trace_compl {X : Type} [Fintype X] [DecidableEq X] (L A : Finset X) :
    traceSide L Aᶜ = (traceSide L A)ᶜ := by ext; simp [traceSide]

private lemma trace_disjoint {X : Type} [DecidableEq X] (L : Finset X) {A B : Finset X}
    (h : Disjoint A B) : Disjoint (traceSide L A) (traceSide L B) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp h (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private lemma trace_compatible {X : Type} [Fintype X] [DecidableEq X] (L : Finset X)
    {A B : Finset X} (h : Compatible A B) : Compatible (traceSide L A) (traceSide L B) := by
  unfold Compatible at *
  rw [← trace_compl, ← trace_compl]
  rcases h with h | h | h | h
  · exact Or.inl (trace_disjoint L h)
  · exact Or.inr (Or.inl (trace_disjoint L h))
  · exact Or.inr (Or.inr (Or.inl (trace_disjoint L h)))
  · exact Or.inr (Or.inr (Or.inr (trace_disjoint L h)))

/-- Sum lengths of all sides inducing the same nontrivial side on the retained leaves.
Hypotheses: a weighted split tree on finite decidable labels, a leaf subset and one of its sides.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
noncomputable def traceLength {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    (L : Finset X) (B : Finset L) : ℝ :=
  if B = ∅ ∨ B = univ then 0 else ∑ A : Finset X, if traceSide L A = B then T.val A else 0

private lemma traceLength_pos {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    (L : Finset X) (B : Finset L) (h : 0 < traceLength T L B) :
    ∃ A, traceSide L A = B ∧ 0 < T.val A := by
  by_contra! hn
  unfold traceLength at h
  split at h
  · exact (lt_irrefl _ h)
  · apply h.not_ge
    apply sum_nonpos
    intro A _
    split_ifs with he
    · exact hn A he
    · exact le_rfl

/-- Tracing the sides of weighted splits preserves nonnegativity, zero empty-side length,
complement symmetry and compatible positive support.
Hypotheses: any weighted tree on a finite decidable leaf type and any subset of its leaves.
Sources: split representation of induced trees, Dinh and Ho (2021), doi:10.3934/math.2021513, §2. -/
theorem traceLength_valid {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    (L : Finset X) : (∀ B, 0 ≤ traceLength T L B) ∧ traceLength T L ∅ = 0 ∧
      (∀ B, traceLength T L Bᶜ = traceLength T L B) ∧ ∀ A B, 0 < traceLength T L A →
        0 < traceLength T L B → Compatible A B := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B
    unfold traceLength
    split
    · exact le_rfl
    · exact sum_nonneg fun A _ => by split_ifs <;> first | exact T.2.1 A | exact le_rfl
  · simp [traceLength]
  · intro B
    by_cases h : B = ∅ ∨ B = univ
    · rcases h with rfl | rfl <;> simp [traceLength]
    have h' : ¬ (Bᶜ = ∅ ∨ Bᶜ = univ) := by
      simpa only [Finset.compl_eq_empty_iff, Finset.compl_eq_univ_iff, or_comm] using h
    simp only [traceLength, ite_eq_right h, ite_eq_right h']
    let e : Finset X ≃ Finset X := ⟨compl, compl, compl_compl, compl_compl⟩
    calc
      _ = ∑ A : Finset X, if traceSide L Aᶜ = Bᶜ then T.val Aᶜ else 0 :=
        (e.sum_comp (fun A => if traceSide L A = Bᶜ then T.val A else 0)).symm
      _ = _ := by simp [trace_compl, T.2.2.2.1]
  · intro A B hA hB
    obtain ⟨a, rfl, ha⟩ := traceLength_pos T L A hA
    obtain ⟨b, rfl, hb⟩ := traceLength_pos T L B hB
    exact trace_compatible L (T.2.2.2.2 a b ha hb)

/-- Restrict the weighted tree to `L`: discard splits with an empty side after restriction, and
sum lengths of all edges inducing the same nontrivial split (suppression of degree-two vertices).
Hypotheses: `T` is a split tree on finitely many taxa with decidable equality, `L` any leaf set.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2, subtree induced by a leaf subset. -/
noncomputable def restrict {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    (L : Finset X) : SplitTree L := ⟨traceLength T L, traceLength_valid T L⟩

/-- The leaf-to-leaf path length is the sum over split sides containing `a` but not `b`, so each
separating edge contributes exactly once.
Hypotheses: a weighted split tree on a finite decidable taxon type, and any two leaf labels.
Sources: Billera, Holmes and Vogtmann (2001), §3.2; Dinh and Ho (2021), §2. -/
noncomputable def pathLength {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    (a b : X) : ℝ := ∑ A : Finset X, if a ∈ A ∧ b ∉ A then T.val A else 0

/-- Restriction preserves the path length between any two retained leaves.
Hypotheses: a weighted split tree on a finite decidable taxon type, a subset `L`, and `a,b ∈ L`.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §2; split-sum calculation. -/
theorem pathLength_restrict {X : Type} [Fintype X] [DecidableEq X] (T : SplitTree X)
    (L : Finset X) (a b : L) : pathLength (restrict T L) a b = pathLength T a.val b.val := by
  classical
  unfold pathLength
  change (∑ B : Finset L, if a ∈ B ∧ b ∉ B then traceLength T L B else 0) = _
  calc
    _ = ∑ B : Finset L, ∑ A : Finset X,
          if traceSide L A = B then (if a ∈ B ∧ b ∉ B then T.val A else 0) else 0 := by
      apply sum_congr rfl
      intro B _
      by_cases h : a ∈ B ∧ b ∉ B
      · have he : B ≠ ∅ := Finset.ne_empty_of_mem h.1
        have hu : B ≠ univ := fun hh => h.2 (hh ▸ mem_univ _)
        simp only [ite_eq_left h, traceLength, ite_eq_right (not_or.mpr ⟨he, hu⟩)]
      · simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro A _
      rw [Fintype.sum_ite_eq]
      simp [traceSide]

/-- Pendant-inclusive BHV distance: the infimum of lengths of polygonal paths whose consecutive
vertices lie in a common split orthant. Each segment is Euclidean; the sum of squares is halved
because each edge has two oriented sides.
Hypotheses: two weighted trees on the same finite decidable taxon type; collapsed edges are zero.
Sources: Billera, Holmes and Vogtmann (2001), §4; Dinh and Ho (2021), §2. -/
noncomputable def bhv {X : Type} [Fintype X] [DecidableEq X] (S T : SplitTree X) : ℝ :=
  sInf {r | ∃ (k : ℕ) (p : Fin (k + 1) → SplitTree X), p 0 = S ∧ p (Fin.last k) = T ∧
    (∀ (i : Fin k) A B, 0 < (p i.castSucc).val A → 0 < (p i.succ).val B → Compatible A B) ∧
    r = ∑ i : Fin k, Real.sqrt ((∑ A : Finset X, ((p i.castSucc).val A - (p i.succ).val A)^2) / 2)}

private noncomputable def chord {X : Type} [Fintype X] [DecidableEq X] (S T : SplitTree X) : ℝ :=
  Real.sqrt ((∑ A : Finset X, (S.val A - T.val A)^2) / 2)

private lemma chord_eq {X : Type} [Fintype X] [DecidableEq X] (S T : SplitTree X) :
    chord S T = dist (WithLp.toLp 2 S.val : EuclideanSpace ℝ (Finset X))
      (WithLp.toLp 2 T.val) / Real.sqrt 2 := by
  rw [chord, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _) _, EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]

private lemma polygon_bound {X : Type} [Fintype X] [DecidableEq X] {k : ℕ}
    (p : Fin (k + 1) → SplitTree X) : chord (p 0) (p (Fin.last k)) ≤
      ∑ i : Fin k, chord (p i.castSucc) (p i.succ) := by
  induction k with
  | zero => simp [chord]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    refine le_trans ?_ (add_le_add (ih (fun i => p i.castSucc)) (le_refl _))
    simp only [chord_eq, ← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (Real.sqrt_nonneg _)

/-- Within one closed orthant, the intrinsic BHV distance is the Euclidean chord length, with
both orientations of each edge counted only once.
Hypotheses: two weighted split trees on the same finite decidable taxa, with every positive split
of the first compatible with every positive split of the second.
Sources: Billera, Holmes and Vogtmann (2001), §4; Dinh and Ho (2021), §2. -/
theorem bhv_eq_of_compatible {X : Type} [Fintype X] [DecidableEq X] (S T : SplitTree X)
    (h : ∀ A B, 0 < S.val A → 0 < T.val B → Compatible A B) :
    bhv S T = Real.sqrt ((∑ A : Finset X, (S.val A - T.val A)^2) / 2) := by
  let lengths := {r : ℝ | ∃ (k : ℕ) (p : Fin (k + 1) → SplitTree X), p 0 = S ∧
    p (Fin.last k) = T ∧ (∀ (i : Fin k) A B, 0 < (p i.castSucc).val A →
    0 < (p i.succ).val B → Compatible A B) ∧ r = ∑ i : Fin k, chord (p i.castSucc) (p i.succ)}
  change sInf lengths = chord S T
  have lower : ∀ r ∈ lengths, chord S T ≤ r := by
    rintro r ⟨k,p,h₁,h₂,_,rfl⟩
    simpa only [h₁, h₂] using polygon_bound p
  have mem : chord S T ∈ lengths := by
    refine ⟨1, ![S,T], rfl, rfl, ?_, ?_⟩
    · intro i; fin_cases i; exact h
    · simp
  exact le_antisymm (csInf_le ⟨_, lower⟩ mem) (le_csInf ⟨_, mem⟩ lower)


private lemma chord_le_bhv {X : Type} [Fintype X] [DecidableEq X] (S T : SplitTree X) :
    chord S T ≤ bhv S T := by
  let O : SplitTree X := ⟨fun _ => 0, by simp⟩
  apply le_csInf
  · refine ⟨_, 2, ![S,O,T], rfl, rfl, ?_, rfl⟩
    intro i
    fin_cases i <;> simp [O, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rintro r ⟨k, p, h₁, h₂, _, rfl⟩
    change chord S T ≤ ∑ i : Fin k, chord (p i.castSucc) (p i.succ)
    simpa only [h₁, h₂] using polygon_bound p

/-- A leaf-to-leaf path length changes by at most `2^|X| √2` times the BHV displacement,
including across orthants. The deliberately nonsharp constant is independent of the trees.
Hypotheses: two weighted split trees on the same finite decidable label set, and any two labels.
Sources: Dinh and Ho (2021), doi:10.3934/math.2021513, §3.1; split-sum derivation. -/
theorem pathLength_lipschitz {X : Type} [Fintype X] [DecidableEq X] (S T : SplitTree X)
    (a b : X) : |pathLength S a b - pathLength T a b| ≤
      (2:ℝ) ^ Fintype.card X * Real.sqrt 2 * bhv S T := by
  let d := dist (WithLp.toLp 2 S.val : EuclideanSpace ℝ (Finset X)) (WithLp.toLp 2 T.val)
  have hc : d ≤ bhv S T * Real.sqrt 2 := by
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mp
    exact (chord_eq S T) ▸ chord_le_bhv S T
  have hcoord (A : Finset X) : |S.val A - T.val A| ≤ d := by
    simpa only [Real.dist_eq] using
      (PiLp.dist_apply_le (WithLp.toLp 2 S.val : EuclideanSpace ℝ (Finset X))
        (WithLp.toLp 2 T.val) A)
  rw [pathLength, pathLength, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _A : Finset X, d := by
      apply Finset.sum_le_sum
      intro A _
      by_cases he : a ∈ A ∧ b ∉ A
      · simpa [he] using hcoord A
      · simp [he, d]
    _ = (2:ℝ) ^ Fintype.card X * d := by simp
    _ ≤ (2:ℝ) ^ Fintype.card X * (bhv S T * Real.sqrt 2) := by gcongr
    _ = _ := by ring

end SplitTree
end Phylogenetics.Supertree
