/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Basic
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Bases

/-!
# Quasi-stationary preferences over consumption streams

A domain of infinite streams contains every eventually constant stream. Prefix closure is the
reading here so that all comparisons of prefixed streams in the axioms are defined. Finite
continuity uses the product topology on finitely many coordinates, not continuity on all
streams. The representation has a separate immediate utility and a geometrically discounted
continuation whose partial sums converge to a finite real limit on the stated domain.

## References

* [Montiel Olea and Strzalecki, *Axiomatization and measurement of quasi-hyperbolic discounting*
  (§II.A–B, advance-access pp. 6–8)][montielolea2014quasihyperbolic].
-/

@[expose] public section

namespace MathlibExt.Economics.IntertemporalChoice

open MathlibExt.DiscountedSum Filter
open scoped Topology

/-- Keep dates `0` through `T` from `x`, and use constant consumption `c` after date `T`.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A, advance-access p. 6)][montielolea2014quasihyperbolic]. -/
def truncate {C : Type*} (x : ℕ → C) (T : ℕ) (c : C) : ℕ → C :=
  fun t => if t ≤ T then x t else c

/-- The domain of all comparisons in the axioms. It contains every ultimately constant stream
and, on the reading here, is closed under adding an arbitrary initial consumption level so the
prefixed comparisons are defined. No common bound on streams or consumption levels is imposed.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A–B, advance-access pp. 6–8)][montielolea2014quasihyperbolic]. -/
structure StreamDomain (C : Type*) where
  /-- Admissible consumption streams. -/
  streams : Set (ℕ → C)
  /-- All ultimately constant streams are admissible. -/
  truncate_mem : ∀ x T c, truncate x T c ∈ streams
  /-- Prefix closure makes the comparisons in Axioms 2–4 meaningful on the reading here. -/
  prepend_mem : ∀ a x, x ∈ streams → (fun t => Nat.casesOn t a x) ∈ streams

namespace StreamDomain

variable {C : Type*} (D : StreamDomain C)

/-- The constant stream at consumption level `c`, which belongs to the domain because it is
ultimately constant.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A, advance-access p. 6)][montielolea2014quasihyperbolic]. -/
def constant (c : C) : D.streams :=
  ⟨fun _ => c, by
    have hc : truncate (fun _ => c) 0 c = fun _ => c := by
      funext t
      simp [truncate]
    rw [← hc]
    exact D.truncate_mem (fun _ => c) 0 c⟩

/-- Add one date at the beginning of a stream, shifting its original date `t` to `t + 1`.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A, advance-access p. 6)][montielolea2014quasihyperbolic]. -/
def prepend (a : C) (x : D.streams) : D.streams :=
  ⟨fun t => Nat.casesOn t a x, D.prepend_mem a x x.property⟩

/-- Parameterize streams constant from date `N` on by their `N + 1` free coordinates. The final
coordinate is the constant tail level. Thus keeping dates `0` through `T` and then appending a
separate tail level is the case `N = T + 1`.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A, advance-access p. 6; Appendix I, step 3, p. 28)][montielolea2014quasihyperbolic]. -/
def finiteStream (N : ℕ) (z : Fin (N + 1) → C) : D.streams :=
  ⟨fun t => z ⟨min t N, Nat.lt_succ_of_le (min_le_right _ _)⟩, by
    let x : ℕ → C := fun t => z ⟨min t N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hx : truncate x N (z (Fin.last N)) = x := by
      funext t
      by_cases ht : t ≤ N
      · simp [truncate, ht]
      · simp [truncate, x, ht, min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge ht)), Fin.last]
    change x ∈ D.streams
    rw [← hx]
    exact D.truncate_mem x N (z (Fin.last N))⟩

/-- Attach a constant continuation to an admissible stream after date `T`. The result is
admissible even if the original stream is not ultimately constant.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A–B, Axiom 7, advance-access pp. 6 and 8)][montielolea2014quasihyperbolic]. -/
def withTail (x : D.streams) (T : ℕ) (c : C) : D.streams :=
  ⟨truncate x T c, D.truncate_mem x T c⟩

end StreamDomain

variable {C : Type*}

/-- The seven axioms: weak order, sensitivity using the same consumption comparison in dates
zero and one, all three initial separability clauses, quasi-stationarity, constant equivalence,
finite continuity, and both strict comparisons in tail continuity. Finite continuity is tested on
streams constant from date `N` on, in the product topology on their `N + 1` free coordinates.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.B, Axioms 1–7, advance-access pp. 7–8)][montielolea2014quasihyperbolic]. -/
structure SatisfiesAxioms [TopologicalSpace C] (D : StreamDomain C)
    (R : D.streams → D.streams → Prop) : Prop where
  /-- Axiom 1, completeness. -/
  complete : ∀ x y, R x y ∨ R y x
  /-- Axiom 1, transitivity. -/
  trans : ∀ x y z, R x y → R y z → R x z
  /-- Axiom 2, strict improvement using the same ordered pair of levels. -/
  sensitivity : ∃ e c c' x,
    PreferenceRelation.StrictPref R (D.prepend c x) (D.prepend c' x) ∧
    PreferenceRelation.StrictPref R (D.prepend e (D.prepend c x)) (D.prepend e (D.prepend c' x))
  /-- Axiom 3(i), the first pair of levels is ranked independently of the common tail. -/
  initialPair : ∀ a b c d z z',
    PreferenceRelation.StrictPref R (D.prepend a (D.prepend b z)) (D.prepend c (D.prepend d z)) ↔
    PreferenceRelation.StrictPref R (D.prepend a (D.prepend b z')) (D.prepend c (D.prepend d z'))
  /-- Axiom 3(ii), the next pair of levels is ranked independently of the common tail. -/
  nextPair : ∀ e a b c d z z',
    PreferenceRelation.StrictPref R
      (D.prepend e (D.prepend a (D.prepend b z))) (D.prepend e (D.prepend c (D.prepend d z))) ↔
    PreferenceRelation.StrictPref R
      (D.prepend e (D.prepend a (D.prepend b z'))) (D.prepend e (D.prepend c (D.prepend d z')))
  /-- Axiom 3(iii), a common initial level does not affect the ranking of continuations. -/
  commonHead : ∀ e e' x y,
    PreferenceRelation.StrictPref R (D.prepend e x) (D.prepend e y) ↔
    PreferenceRelation.StrictPref R (D.prepend e' x) (D.prepend e' y)
  /-- Axiom 4, inserting a common level after the first date preserves strict rankings. -/
  quasiStationarity : ∀ e c x y,
    PreferenceRelation.StrictPref R (D.prepend e (D.prepend c x)) (D.prepend e (D.prepend c y)) ↔
    PreferenceRelation.StrictPref R (D.prepend e x) (D.prepend e y)
  /-- Axiom 5, each stream has a constant equivalent. -/
  constantEquivalence : ∀ x, ∃ c, R x (D.constant c) ∧ R (D.constant c) x
  /-- Axiom 6, the upper and lower strict contours in each finite product are open. -/
  finiteContinuity : ∀ T (x : Fin (T + 2) → C),
    IsOpen {y | PreferenceRelation.StrictPref R (D.finiteStream (T + 1) y)
      (D.finiteStream (T + 1) x)} ∧
    IsOpen {y | PreferenceRelation.StrictPref R (D.finiteStream (T + 1) x)
      (D.finiteStream (T + 1) y)}
  /-- Axiom 7, strict comparisons to the constant eventually survive truncation to that level. -/
  tailContinuity : ∀ x c,
    (PreferenceRelation.StrictPref R x (D.constant c) →
      ∃ τ, ∀ T ≥ τ, PreferenceRelation.StrictPref R (D.withTail x T c) (D.constant c)) ∧
    (PreferenceRelation.StrictPref R (D.constant c) x →
      ∃ τ, ∀ T ≥ τ, PreferenceRelation.StrictPref R (D.constant c) (D.withTail x T c))

/-- The discounted tail has partial sums converging in `ℝ`. This permits conditionally
convergent series, which `Summable` over `ℝ` would exclude.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(Appendix I, proof of Theorem 1, step 7, advance-access p. 31)][montielolea2014quasihyperbolic]. -/
def TailConverges (v : C → ℝ) (δ : ℝ) (x : ℕ → C) : Prop :=
  ∃ L, Tendsto (truncatedValue δ fun n => v (x (n + 1))) atTop (𝓝 L)

/-- The value of a stream with immediate utility `u` and tail utility `v`, with weights
`δ ^ (n + 1)` on date `n + 1`. Use `Represents` when interpreting it as a preference value:
that predicate ensures the limit of the discounted partial sums exists.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.B, Eq. (4), advance-access p. 7)][montielolea2014quasihyperbolic]. -/
noncomputable def streamValue (u v : C → ℝ) (δ : ℝ) (x : ℕ → C) : ℝ :=
  u (x 0) + δ * limUnder atTop (truncatedValue δ fun n => v (x (n + 1)))

/-- The geometric-tail representation by the specified functions: both are continuous and
nonconstant, the discount is strictly between zero and one, the partial sums converge in `ℝ`
(Appendix I, Step 7, p. 31), and the values represent the entire weak preference on its domain.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A–B, Eq. (4) and Theorem 1, advance-access pp. 6–8; Appendix I,
Theorem 1, step 7, pp. 29–31)][montielolea2014quasihyperbolic]. -/
def Represents [TopologicalSpace C] (D : StreamDomain C) (R : D.streams → D.streams → Prop)
    (u v : C → ℝ) (δ : ℝ) : Prop :=
  Continuous u ∧ Continuous v ∧ (∃ a b, u a ≠ u b) ∧ (∃ a b, v a ≠ v b) ∧
    0 < δ ∧ δ < 1 ∧
    (∀ x : D.streams, TailConverges v δ x.val) ∧
    ∀ x y : D.streams, R x y ↔ streamValue u v δ y ≤ streamValue u v δ x

end MathlibExt.Economics.IntertemporalChoice
