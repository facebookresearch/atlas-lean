/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped BigOperators Topology

namespace MathlibExt.Economics.DynamicPreferenceForFlexibility

abbrev Lottery (k : ℕ) (H : Type*) [MeasurableSpace H] :=
  ProbabilityMeasure (Fin k × H)

abbrev Menu (k : ℕ) (H : Type*) [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] :=
  NonemptyCompacts (Lottery k H)

abbrev Weight := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

structure Environment (n k : ℕ) (H : Type*)
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] where
  unfold : H ≃ₜ (Fin n → Menu k H)
  lotteryMix : Weight → Lottery k H → Lottery k H → Lottery k H
  lotteryMix_eq : ∀ t p q, (lotteryMix t p q : Measure (Fin k × H)) =
    ENNReal.ofReal t.val • (p : Measure (Fin k × H)) +
      ENNReal.ofReal (1 - t.val) • (q : Measure (Fin k × H))
  menuMix : Weight → Menu k H → Menu k H → Menu k H
  mem_menuMix : ∀ t x y r, r ∈ menuMix t x y ↔
    ∃ p ∈ x, ∃ q ∈ y, r = lotteryMix t p q
  baseline : H
  truncate : ℕ → H → H
  continuous_truncate : ∀ d, Continuous (truncate d)
  truncate_zero : ∀ f, truncate 0 f = baseline
  truncate_succ : ∀ d f s,
    (unfold (truncate (d + 1) f) s : Set (Lottery k H)) =
      (fun p : Lottery k H => p.map (Prod.map id (truncate d))) ''
        (unfold f s : Set (Lottery k H))
  truncate_tendsto : ∀ f, Filter.Tendsto (fun d => truncate d f) Filter.atTop (𝓝 f)

noncomputable def degenerate (k : ℕ) (H : Type*) [MeasurableSpace H]
    (m : Fin k) (f : H) : Lottery k H :=
  ⟨Measure.dirac (m, f), inferInstance⟩

noncomputable def Environment.mix {n k : ℕ} {H : Type*}
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (E : Environment n k H)
    (t : Weight) (f g : H) : H :=
  E.unfold.symm (fun s => E.menuMix t (E.unfold f s) (E.unfold g s))

noncomputable def Environment.constant {n k : ℕ} {H : Type*}
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (E : Environment n k H)
    (x : Menu k H) : H :=
  E.unfold.symm (fun _ => x)

noncomputable def Environment.atState {n k : ℕ} {H : Type*}
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (E : Environment n k H)
    (reference x : Menu k H) (s : Fin n) : H :=
  E.unfold.symm (Function.update (fun _ => reference) s x)

def Environment.statePref {n k : ℕ} {H : Type*}
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (E : Environment n k H)
    (R : H → H → Prop) (reference : Menu k H) (s : Fin n)
    (x y : Menu k H) : Prop :=
  R (E.atState reference x s) (E.atState reference y s)

def Environment.stateIndiff {n k : ℕ} {H : Type*}
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] (E : Environment n k H)
    (R : H → H → Prop) (reference : Menu k H) (s : Fin n)
    (x y : Menu k H) : Prop :=
  E.statePref R reference s x y ∧ E.statePref R reference s y x

structure Axioms {n k : ℕ} {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (E : Environment n k H) (R : H → H → Prop) (reference : Menu k H) : Prop where
  statewiseNontrivial : ∀ s, ∃ x y,
    E.statePref R reference s x y ∧ ¬ E.statePref R reference s y x
  complete : ∀ f g, R f g ∨ R g f
  transitive : ∀ f g h, R f g → R g h → R f h
  closedUpper : ∀ g, IsClosed {f | R f g}
  closedLower : ∀ g, IsClosed {f | R g f}
  independence : ∀ f g h (t : Weight), 0 < t.val → t.val < 1 →
    (R f g ∧ ¬ R g f) →
      R (E.mix t f h) (E.mix t g h) ∧ ¬ R (E.mix t g h) (E.mix t f h)
  monotonicity : ∀ x y s, E.statePref R reference s (x ⊔ y) x
  separability : ∀ (p q : Lottery k H), p.map Prod.fst = q.map Prod.fst →
    p.map Prod.snd = q.map Prod.snd →
      ∀ s, E.stateIndiff R reference s ({p} ⊔ {q}) {p}
  aggregateStationarity : ∀ f g m, R f g ↔
    R (E.constant {degenerate k H m f}) (E.constant {degenerate k H m g})
  singletonTiming : ∀ (t : Weight) m f g s,
    E.stateIndiff R reference s
      {E.lotteryMix t (degenerate k H m f) (degenerate k H m g)}
      {degenerate k H m (E.mix t f g)}
  continuationRationality : ∀ m f g s,
    E.statePref R reference s {degenerate k H m f} {degenerate k H m g} →
      E.stateIndiff R reference s
        ({degenerate k H m f} ⊔ {degenerate k H m g}) {degenerate k H m f}
  historyIndependence : ∀ x y m s s' s'',
    E.statePref R reference s'
      {degenerate k H m (E.atState reference x s)}
      {degenerate k H m (E.atState reference y s)} →
    E.statePref R reference s''
      {degenerate k H m (E.atState reference x s)}
      {degenerate k H m (E.atState reference y s)}

abbrev Utility (k : ℕ) := {u : Fin k → ℝ // ∑ m, u m = 0}

def zeroUtility (k : ℕ) : Utility k := ⟨fun _ => 0, by simp⟩

def Nice {k : ℕ} (μ : ProbabilityMeasure (Utility k)) : Prop :=
  Integrable (fun u : Utility k => u.val) (μ : Measure (Utility k)) ∧
    ∑ m, (∫ u : Utility k, u.val ∂(μ : Measure (Utility k))) m = 0

structure Parameters (n k : ℕ) where
  measures : Fin n → ProbabilityMeasure (Utility k)
  transition : Fin n → Fin n → ℝ
  discount : ℝ

noncomputable def score {n k : ℕ} {H : Type*} [MeasurableSpace H]
    (V : H → Fin n → ℝ) (δ : ℝ) (s : Fin n) (u : Utility k)
    (p : Lottery k H) : ℝ :=
  (∫ m : Fin k, u.val m ∂(p.map Prod.fst : Measure (Fin k))) +
    δ * ∫ g : H, V g s ∂(p.map Prod.snd : Measure H)

def Represents {n k : ℕ} {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    (E : Environment n k H) (R : H → H → Prop) (A : Parameters n k) : Prop :=
  (∀ s, Nice (A.measures s)) ∧
  (∃ s, (A.measures s : Measure (Utility k)) {zeroUtility k} ≠ 1) ∧
  (∀ s t, 0 < A.transition s t) ∧
  (∀ s, ∑ t, A.transition s t = 1) ∧
  (0 < A.discount ∧ A.discount < 1) ∧
  ∃ (π : Fin n → ℝ) (V : H → Fin n → ℝ) (W : H → Fin n → Utility k → ℝ),
    (∀ s, 0 ≤ π s) ∧ (∑ s, π s = 1) ∧
    (∀ t, ∑ s, π s * A.transition s t = π t) ∧
    (∀ s, Continuous (fun f => V f s)) ∧
    (∀ (f : H) (s : Fin n) (u : Utility k) (p : Lottery k H), p ∈ E.unfold f s →
      Integrable (fun m : Fin k => u.val m) (p.map Prod.fst : Measure (Fin k)) ∧
      Integrable (fun g : H => V g s) (p.map Prod.snd : Measure H)) ∧
    (∀ f s u, IsGreatest
      ((score V A.discount s u) '' (E.unfold f s : Set (Lottery k H))) (W f s u)) ∧
    (∀ f s, Integrable (W f s) (A.measures s : Measure (Utility k))) ∧
    (∀ f s, V f s = ∑ t, A.transition s t *
      ∫ u : Utility k, W f t u ∂(A.measures t : Measure (Utility k))) ∧
    (∀ f g, R f g ↔ (∑ s, V g s * π s) ≤ ∑ s, V f s * π s)

def dilation {k : ℕ} (scale : ℝ) (D : Set (Utility k)) : Set (Utility k) :=
  {v | ∃ u ∈ D, ∀ m, v.val m = scale * u.val m}

/-- **Representation of dynamic preference for flexibility.** On the compact metric space of
state-contingent infinite-horizon consumption problems, Axioms 1–9 are equivalent to existence
of a DPF representation. Any two representations have equal transition matrices and discounts,
and their utility measures agree up to one common positive dilation:
`μ_s(D) = μ'_s(λ D)` for every state and every Borel utility set.

The finite nonempty state and prize spaces are written as `Fin n` and `Fin k`. The environment
uses the weak topology of Borel probabilities and the Vietoris topology of nonempty compact
menus, which is the Hausdorff metric topology in this compact metrizable setting. Its
homeomorphism defines statewise mixing, so the identification is affine. As in the construction
in Appendix B, continuous finite-horizon truncations replace depth-zero continuations by a
fixed baseline, commute with unfolding and push-forward, and converge to the original problem.
Recursive values are continuous, all displayed expectations are integrable, and `IsGreatest`
specifies an attained maximum rather than a totalized supremum.

Source: R. V. Krishna and P. Sadowski, "Dynamic preference for flexibility", Econometrica 82(2)
(2014), 655–703, https://doi.org/10.3982/ECTA10072, Sections 3.1–3.4 (Definition 3 and Theorem 1)
and Appendix B. -/
theorem_wanted representation_iff_axioms_and_unique
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (H : Type*)
    [MetricSpace H] [CompactSpace H] [Nonempty H] [MeasurableSpace H] [BorelSpace H]
    (E : Environment n k H) (R : H → H → Prop) (reference : Menu k H) :
    (Axioms E R reference ↔ ∃ A : Parameters n k, Represents E R A) ∧
    (∀ A B : Parameters n k, Represents E R A → Represents E R B →
      A.transition = B.transition ∧ A.discount = B.discount ∧
        ∃ scale : ℝ, 0 < scale ∧ ∀ s (D : Set (Utility k)), MeasurableSet D →
          (A.measures s : Measure (Utility k)) D =
            (B.measures s : Measure (Utility k)) (dilation scale D))

end MathlibExt.Economics.DynamicPreferenceForFlexibility
