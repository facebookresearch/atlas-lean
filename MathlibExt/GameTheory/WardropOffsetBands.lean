/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! # Sharp route-offset identification from Wardrop observations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WardropOffsetBands

/-- **Path through observed equilibrium comparisons.** The reference generalized costs
already include some offsets consistent with all observations. In observation $t$, a used
route $i$ costs no more than any alternative $j$. A directed comparison step $i\to j$ has
length equal to the observed cost of $j$ minus that of $i$. A path may use different
observations at successive steps; a path from a route to itself may have length zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, compares used routes
with alternatives. The directed observation paths are defined here. -/
inductive Path {T I : Type*} (used : T → I → Prop) (c : T → I → ℝ) : I → I → ℝ → Prop
  | nil (i) : Path used c i i 0
  | cons {i j k : I} (t : T) (active : used t i) {l : ℝ} (rest : Path used c j k l) :
      Path used c i k ((c t j - c t i) + l)

/-- **Full interval of observationally compatible offset differences.** For reference
costs satisfying the used-route minimum condition, shift route $i$ by a constant $z_i$ in
every observation. Assume each route is used at least once. Write $d(i,j)$ for the infimum
of all directed comparison-path lengths from $i$ to $j$. Exactly the shifts with
$-d(j,i)≤z_i-z_j≤d(i,j)$ are attainable as differences while all used routes remain
minimal. Both endpoints are included, even if no path attains its length infimum. These
are differences of additional offsets, so a known reference difference must be added to
obtain the corresponding interval for the original offsets. Ties on unused routes are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, supplies the equilibrium
comparison. The offset interval and attainment are proved here. -/
theorem identify {T I : Type*} (used : T → I → Prop) (c : T → I → ℝ)
    (observed : ∀ i, ∃ t, used t i) (base : ∀ t i, used t i → ∀ j, c t i ≤ c t j) (i j : I) :
    let d := fun a b => sInf {l | Path used c a b l}
    let fit := fun z : I → ℝ => ∀ t a, used t a → ∀ b, c t a + z a ≤ c t b + z b
    ∀ v : ℝ, (∃ z, fit z ∧ z i - z j=v) ↔ v ∈ Set.Icc (-d j i) (d i j) := by
  intro d fit
  have avail a b : Set.Nonempty {l | Path used c a b l} := by
    obtain ⟨t, h⟩ := observed a; exact ⟨_, Path.cons t h (Path.nil b)⟩
  have non {a b l} (h : Path used c a b l) : 0 ≤ l := by
    induction h with
    | nil => rfl
    | @cons a b k t act l _ ih => linarith [base t a act b]
  have lower a b : BddBelow {l | Path used c a b l} := ⟨0, fun _ h => non h⟩
  have near {a b l} (p : Path used c a b l) : d a b ≤ l := csInf_le (lower a b) p
  have pos a b : 0 ≤ d a b := le_csInf (avail a b) (fun _ h => non h)
  have self a : d a a=0 := le_antisymm (near (Path.nil a)) (pos a a)
  have tri t a (act : used t a) b k : d a k - (c t b - c t a) ≤ d b k := by
    apply le_csInf (avail b k); intro l path; linarith [near (Path.cons t act path)]
  have clip k h : fit (fun a => min (d a k) h) := by
    intro t a act b; dsimp only; have x := tri t a act b k; have y := base t a act b
    rcases le_total (d b k) h with low|high
    · rw [min_eq_left low]; linarith [min_le_left (d a k) h]
    · rw [min_eq_right high]; linarith [min_le_right (d a k) h]
  have bound {z} (good : fit z) a b : z a - z b ≤ d a b := by
    apply le_csInf (avail a b); intro l p; induction p with
    | nil => simp
    | @cons u v k t h l _ ih => linarith [good t u h v]
  intro v; constructor
  · rintro ⟨z, ok, rfl⟩; exact ⟨by linarith [bound ok j i], bound ok i j⟩
  · rintro ⟨lo, hi⟩; by_cases sign : 0 ≤ v
    · refine ⟨_, clip j v, ?_⟩; rw [self, min_eq_left sign, min_eq_right hi, sub_zero]
    · have nv : 0 ≤ -v := by linarith
      refine ⟨_, clip i (-v), ?_⟩
      rw [self, min_eq_left nv, min_eq_right (by linarith : -v ≤ d j i)]; ring

end MathlibExt.GameTheory.WardropOffsetBands
