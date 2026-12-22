/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# A bounded mass for flagged split rank-three bundles
-/
namespace SplitFlaggedBundleMass
open Finset
private abbrev V :=
  Fin 3 → ℤ

private def adm (v : V) : Prop :=
  v 0 ≥ v 1 ∧ v 1 ≥ v 2 ∧ v 0 + v 1 + v 2 = 0 ∧ v 0 - v 2 ≤ 6

private instance instSplittingDegreeTest (v : V) : Decidable (adm v) := by
  unfold adm
  infer_instance

private def ds (i : Fin 10) : V :=
  ![![0, 0, 0], ![1, 0, -1], ![1, 1, -2], ![2, -1, -1], ![2, 0, -2], ![2, 1, -3],
      ![2, 2, -4], ![3, -1, -2], ![3, 0, -3], ![4, -2, -2]]
    i

private lemma uniqueDeg (v : V) : adm v ↔ ∃! i : Fin 10, ds i = v := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; let a : Fin 5 := ⟨(v 0).toNat, by omega⟩
    let b : Fin 5 := ⟨(v 1 + 2).toNat, by omega⟩
    let w : V := ![a.val, (b.val : ℤ) - 2, -(a.val : ℤ) - b.val + 2]
    have eq : w = v := by funext j; fin_cases j <;> dsimp [w, a, b] <;> omega
    have e : adm w := eq.symm ▸ ⟨h1, h2, h3, h4⟩; rw [← eq]
    obtain ⟨i, hi⟩ :=
      (by decide +kernel :
          ∀ a b : Fin 5,
            let w : V := ![a.val, (b.val : ℤ) - 2, -(a.val : ℤ) - b.val + 2]
            adm w → ∃ i : Fin 10, ∀ j, ds i j = w j)
        a b e
    refine ⟨i, funext hi, ?_⟩; intro k hk
    exact
      (by decide +kernel : ∀ k i : Fin 10, (∀ j, ds k j = ds i j) → k = i) k i
        (fun j => (congrFun hk j).trans (hi j).symm)
  · rintro ⟨i, hi, _⟩; rw [← hi]; exact (by decide +kernel : ∀ i : Fin 10, adm (ds i)) i

private def mults (v : V) (j : Fin 3) : ℕ :=
  ((univ : Finset (Fin 3)).filter fun k => v k = v j).card

private def starts (v : V) (j : Fin 3) : Bool :=
  decide (∀ k : Fin 3, k < j → v k ≠ v j)

private def gl (k : ℕ) : ℕ :=
  ∏ i ∈ range k, (5 ^ k - 5 ^ i)

private def cells (v : V) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if v i > v j then (v i - v j + 1).toNat else 0

private def gorder (v : V) : ℕ :=
  5 ^ (cells v) * (∏ k : Fin 3, if starts v k then gl (mults v k) else 1) / 4

private def flagOrbits (v : V) : ℕ :=
  6 / (∏ k : Fin 3, if starts v k then (mults v k).factorial else 1)

private def aut : Fin 10 → ℕ :=
  ![372000, 1250000, 187500000, 187500000, 781250000, 19531250000, 2929687500000,
    19531250000, 488281250000, 2929687500000]

private lemma amounts :
    (∀ i : Fin 10, gorder (ds i) = aut i) ∧
      (∑ i : Fin 10, flagOrbits (ds i)) = 43 ∧
        (∑ i : Fin 10, 1 / (aut i : ℚ)) = 317891423 / 90820312500000 ∧
          (∑ i : Fin 10, 186 / (aut i : ℚ)) = 317891423 / 488281250000 :=
  by decide +kernel

private abbrev Q :=
  ZMod 5

private def pt (i : Fin 31) : Fin 3 → Q :=
  if i.val < 25 then ![1, (i.val / 5 : ℕ), (i.val % 5 : ℕ)]
  else if i.val < 30 then ![0, 1, (i.val - 25 : ℕ)] else ![0, 0, 1]

private def flag :=
  ((univ : Finset (Fin 31 × Fin 31)).filter fun x =>
    (∑ j : Fin 3, pt x.1 j * pt x.2 j) = 0)

private def pivot (v : Fin 3 → Q) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

private instance instPivotTest (v : Fin 3 → Q) : Decidable (pivot v) := by
  unfold pivot
  infer_instance

private lemma flags :
    flag.card = 186 ∧
      (∀ v : Fin 3 → Q, pivot v ↔ ∃ i : Fin 31, ∀ j, pt i j = v j) ∧
        (∀ i : Fin 31,
          ((univ : Finset (Fin 31)).filter fun k =>
                (∑ j : Fin 3, pt i j * pt k j) = 0).card =
            6) :=
  by decide +kernel

/-- **A finite flagged mass on the projective line over five.**
On $\mathbf P^1_{\mathbf F_5}$ take $E=\mathcal O(a)\oplus\mathcal O(b)\oplus\mathcal O(c)$
with fixed determinant trivialization, $a\ge b\ge c$, $a+b+c=0$ and $a-c\le6$.
There are ten splitting types and 43 isomorphism classes after choosing a complete
flag at one rational point. The unflagged sum of reciprocal automorphism orders is
$317891423/90820312500000$; the flagged sum is $317891423/488281250000$.

For distinct degrees $d$ let $m_d$ be their multiplicities. A map from a lower
summand of degree $e$ to a higher one of degree $d$ has $d-e+1$ free coefficients.
All maps in the opposite direction vanish, and the diagonal blocks must be
invertible. The constant diagonal blocks realize all four nonzero determinants.
Thus the determinant-one automorphism order is
$$5^{\sum_{d>e}m_dm_e(d-e+1)}\prod_d|\mathrm{GL}_{m_d}(5)|/4.$$
At the chosen point the image is the parabolic subgroup preserving the degree
filtration, with determinant one. Its orbits on complete flags are the refinements
in relative position, numbering $6/\prod_d m_d!$ by the Bruhat decomposition.
The diagonal torus in an adapted basis allows determinant adjustment. A line and
an incident plane give a flag: there are 31 lines, each in six planes. Hence each
unflagged weight is multiplied by 186 by orbit–stabilizer. The cutoff on the spread
of the degrees is essential; this is not the full Tamagawa mass.

Source: J. Lurie, [Weil’s Conjecture for Function Fields](https://swc-math.github.io/aws/2019/2019LurieNotes.pdf#page=13),
Proposition 2.4 and the mass interpretation, pp. 13–14; see also Exercises 5.29–5.31,
pp. 36–37. The automorphism weighting is from the lecture. The splitting interval,
flag refinement and exact masses are derived here. -/
public theorem flagged_mass_of_split_rank_three_bundles_on_the_projective_line_over_five :
    ∃ v : Fin 10 → Fin 3 → ℤ,
      ∃ o f : Fin 10 → ℕ,
        ∃ p : Fin 31 → Fin 3 → ZMod 5,
          (∀ w : Fin 3 → ℤ,
              (w 0 ≥ w 1 ∧ w 1 ≥ w 2 ∧ w 0 + w 1 + w 2 = 0 ∧ w 0 - w 2 ≤ 6) ↔
                ∃! i, v i = w) ∧
            (∀ i,
                let w := v i
                let d (j : Fin 3) :=
                  ((univ : Finset (Fin 3)).filter fun k => w k = w j).card
                let firstDegree (j : Fin 3) := decide (∀ k : Fin 3, k < j → w k ≠ w j)
                let e :=
                  ∑ j : Fin 3,
                    ∑ k : Fin 3, if w j > w k then (w j - w k + 1).toNat else 0
                o i =
                    5 ^ e *
                        (∏ j : Fin 3,
                          if firstDegree j then ∏ h ∈ range (d j), (5 ^ (d j) - 5 ^ h)
                          else 1) /
                      4 ∧
                  f i = 6 / (∏ j : Fin 3, if firstDegree j then (d j).factorial else 1)) ∧
              (∀ w : Fin 3 → ZMod 5,
                  (w 0 = 1 ∨ (w 0 = 0 ∧ w 1 = 1) ∨ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 1)) ↔
                    ∃ i : Fin 31, ∀ j, p i j = w j) ∧
                (∀ i j : Fin 31, (∀ k, p i k = p j k) → i = j) ∧
                  (∀ i : Fin 31,
                      ((univ : Finset (Fin 31)).filter fun k =>
                            (∑ j : Fin 3, p i j * p k j) = 0).card =
                        6) ∧
                    let flags :=
                      ((univ : Finset (Fin 31 × Fin 31)).filter fun x =>
                          (∑ j : Fin 3, p x.1 j * p x.2 j) = 0).card
                    flags = 186 ∧
                      (∑ i : Fin 10, f i) = 43 ∧
                        (∑ i : Fin 10, 1 / (o i : ℚ)) = 317891423 / 90820312500000 ∧
                          (∑ i : Fin 10, flags / (o i : ℚ)) = 317891423 / 488281250000 := by
  refine
    ⟨ds, fun i => gorder (ds i), fun i => flagOrbits (ds i), pt, uniqueDeg, fun _ =>
      ⟨rfl, rfl⟩, flags.2.1, by decide +kernel, flags.2.2, ?_⟩
  intro n; have eq : n = 186 := flags.1; rw [eq]; simp only [amounts.1]
  exact ⟨True.intro, amounts.2.1, amounts.2.2.1, amounts.2.2.2⟩


end SplitFlaggedBundleMass
