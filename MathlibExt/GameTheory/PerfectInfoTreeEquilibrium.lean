/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PerfectInfoTreePayoff
public import MathlibExt.GameTheory.MixedNashExistence

/-! # Equilibrium transport for the perfect-information embedding

Pure and independently mixed strategic forms have the same payoffs before
and after the information-set embedding.

The general n-player construction and proofs here are derived from the
pinned Lean definitions and lemmas. The chapter headings give background.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’, and
§3.7, ‘Extensive Games and Their Strategic Form’.
-/

@[expose] public section

open scoped BigOperators
open Convexity Function

namespace MathlibExt.GameTheory
namespace StrategicGame

universe u v w
variable {ι : Type u} {A : ι → Type v} {B : ι → Type w}

private theorem piCongrRight_update [DecidableEq ι] (e : ∀ j, A j ≃ B j)
    (s : ∀ j, A j) (i : ι) (a : A i) :
    Equiv.piCongrRight e (update s i a) = update (Equiv.piCongrRight e s) i (e i a) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [Equiv.piCongrRight]
  · simp [Equiv.piCongrRight, update_of_ne hj]

/-- Pointwise strategy equivalences preserving all pure payoffs preserve
and reflect pure Nash equilibrium.

Derived here by transporting every unilateral deviation in both directions.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’. -/
theorem isNash_iff_piCongrRight [DecidableEq ι] (G : StrategicGame ι A) (H : StrategicGame ι B)
    (e : ∀ i, A i ≃ B i) (hpay : ∀ i s, H.payoff i (Equiv.piCongrRight e s) = G.payoff i s)
    (s : ∀ i, A i) : G.IsNash s ↔ H.IsNash (Equiv.piCongrRight e s) := by
  rw [isNash_iff_update_le, isNash_iff_update_le]
  constructor
  · intro h i b
    obtain ⟨a, rfl⟩ := (e i).surjective b
    rw [← piCongrRight_update, hpay, hpay]
    exact h i a
  · intro h i a
    have hh := h i (e i a)
    rw [← piCongrRight_update, hpay, hpay] at hh
    exact hh

/-- Transport distributions over pure strategies by relabelling their
support along a bijection. Its inverse uses the inverse bijection.

Derived here for the finite-game mixed strategic form.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’. -/
noncomputable def mixedStrategyCongr {X : Type v} {Y : Type w} (e : X ≃ Y) :
    StdSimplex ℝ X ≃ StdSimplex ℝ Y where
  toFun s := s.map e
  invFun s := s.map e.symm
  left_inv s := by
    have he : (e.symm : Y → X) ∘ e = id := funext e.symm_apply_apply
    change (s.map e).map e.symm = s
    rw [← StdSimplex.map_comp, he, StdSimplex.map_id]
  right_inv s := by
    have he : (e : X → Y) ∘ e.symm = id := funext e.apply_symm_apply
    change (s.map e.symm).map e = s
    rw [← StdSimplex.map_comp, he, StdSimplex.map_id]

/-- The probability of a pure strategy is the probability of its image.

Derived here from the pushforward of the simplex weights.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’. -/
theorem mixedStrategyCongr_weights {X : Type v} {Y : Type w} (e : X ≃ Y)
    (s : StdSimplex ℝ X) (x : X) : (mixedStrategyCongr e s).weights (e x) = s.weights x := by
  change s.weights.mapDomain e (e x) = s.weights x
  rw [Finsupp.mapDomain_equiv_apply, e.symm_apply_apply]

/-- Strategy bijections preserving pure payoffs preserve independently
mixed payoffs, by reindexing the sum over all pure profiles.

Derived here from equality of the probability of each corresponding pure profile.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’. -/
theorem expectedPayoff_piCongrRight [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] (G : StrategicGame ι A) (H : StrategicGame ι B) (e : ∀ i, A i ≃ B i)
    (hpay : ∀ i s, H.payoff i (Equiv.piCongrRight e s) = G.payoff i s)
    (s : ∀ i, StdSimplex ℝ (A i)) (p : ι) :
    MixedNashExistence.expectedPayoff H.payoff (fun i => mixedStrategyCongr (e i) (s i)) p =
      MixedNashExistence.expectedPayoff G.payoff s p := by
  unfold MixedNashExistence.expectedPayoff
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight e)
  intro v
  rw [hpay]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (mixedStrategyCongr_weights (e i) (s i) (v i)).symm

/-- The same bijections preserve and reflect mixed Nash equilibrium.

Derived here by transporting the mixed unilateral deviations using the simplex equivalences.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’. -/
theorem isMixedNash_iff_piCongrRight [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, Fintype (B i)] (G : StrategicGame ι A) (H : StrategicGame ι B) (e : ∀ i, A i ≃ B i)
    (hpay : ∀ i s, H.payoff i (Equiv.piCongrRight e s) = G.payoff i s)
    (s : ∀ i, StdSimplex ℝ (A i)) :
    MixedNashExistence.IsMixedNash G.payoff s ↔
      MixedNashExistence.IsMixedNash H.payoff (fun i => mixedStrategyCongr (e i) (s i)) := by
  let f (i : ι) := mixedStrategyCongr (e i)
  have hv (μ : ∀ i, StdSimplex ℝ (A i)) (p : ι) :
      MixedNashExistence.expectedPayoff H.payoff (Equiv.piCongrRight f μ) p =
        MixedNashExistence.expectedPayoff G.payoff μ p := expectedPayoff_piCongrRight G H e hpay μ p
  change MixedNashExistence.IsMixedNash G.payoff s ↔
    MixedNashExistence.IsMixedNash H.payoff (Equiv.piCongrRight f s)
  unfold MixedNashExistence.IsMixedNash
  constructor
  · intro h i b
    obtain ⟨a, rfl⟩ := (f i).surjective b
    rw [← piCongrRight_update, hv, hv]
    exact h i a
  · intro h i a
    have hh := h i (f i a)
    rw [← piCongrRight_update, hv, hv] at hh
    exact hh

end StrategicGame

namespace PerfectInfoChanceGame

universe u
variable {ι : Type u}

/-- Pure Nash equilibria correspond in both directions under the owned-plan equivalence.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’, and
§3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem isNash_toOwnedExtensive_iff [DecidableEq ι] (t : PerfectInfoChanceGame ι)
    (s : ∀ i, t.Strategy i) :
    t.toOwnedExtensive.toStrategicGame.IsNash (fun i => t.ownedStrategyEquiv i (s i)) ↔
      t.strategicForm.IsNash s :=
  (StrategicGame.isNash_iff_piCongrRight t.strategicForm t.toOwnedExtensive.toStrategicGame
    t.ownedStrategyEquiv (fun i s => t.payoff_toOwnedExtensive s i) s).symm

/-- Mixed Nash equilibria correspond in both directions by relabelling each
player's distribution over complete pure strategies.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.2, ‘Bimatrix Games and the Best Response Condition’, and
§3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem isMixedNash_toOwnedExtensive_iff [Fintype ι] [DecidableEq ι]
    (t : PerfectInfoChanceGame ι) (s : ∀ i, StdSimplex ℝ (t.Strategy i)) :
    MixedNashExistence.IsMixedNash t.toOwnedExtensive.toStrategicGame.payoff
        (fun i => StrategicGame.mixedStrategyCongr (t.ownedStrategyEquiv i) (s i)) ↔
      MixedNashExistence.IsMixedNash t.strategicForm.payoff s :=
  (StrategicGame.isMixedNash_iff_piCongrRight t.strategicForm t.toOwnedExtensive.toStrategicGame
    t.ownedStrategyEquiv (fun i s => t.payoff_toOwnedExtensive s i) s).symm

/-- Any backward-induction profile gives a pure Nash equilibrium in the
embedded strategic form, including games with chance nodes.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.8, ‘Subgame Perfect Equilibria’. -/
theorem isNash_toOwnedExtensive_of_backwardInduction [Finite ι] [DecidableEq ι]
    (t : PerfectInfoChanceGame ι) {s : ∀ i, t.Strategy i} (hs : t.IsBackwardInduction s) :
    t.toOwnedExtensive.toStrategicGame.IsNash (fun i => t.ownedStrategyEquiv i (s i)) := by
  let := Fintype.ofFinite ι
  exact (t.isNash_toOwnedExtensive_iff s).mpr hs.isSubgamePerfect.isNash

/-- The pinned deterministic tree type gets the same owner-indexed
embedding by the existing inclusion into trees with chance.

Derived here by composing the two pure-strategy equivalences.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
def deterministicOwnedStrategyEquiv [DecidableEq ι] (t : PerfectInfoGame ι) (i : ι) :
    PerfectInfoGame.Strategy.{u, 0} t i ≃
      ExtensiveFormGame.PureStrategy (ofPerfectInfoGame t).OwnedAct i :=
  (strategyEquiv t i).symm.trans ((ofPerfectInfoGame t).ownedStrategyEquiv i)

/-- For the pinned deterministic tree type, the composed strategy
bijection preserves the original induced normal form's payoff.

Derived here by composing the chance-tree payoff identity with the pinned deterministic bridge.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.7, ‘Extensive Games and Their Strategic Form’. -/
theorem deterministicPayoff_toOwnedExtensive [DecidableEq ι] (t : PerfectInfoGame ι)
    (s : ∀ i, PerfectInfoGame.Strategy.{u, 0} t i) (p : ι) :
    (ofPerfectInfoGame t).toOwnedExtensive.toStrategicGame.payoff p
        (fun i => deterministicOwnedStrategyEquiv t i (s i)) =
      (PerfectInfoGame.inducedGame t).payoff p s := by
  let q (i : ι) := (strategyEquiv t i).symm (s i)
  have hp := inducedGame_payoff_toStrategy q p
  have hq : (fun i => toStrategy i (q i)) = s :=
    funext fun i => (strategyEquiv t i).apply_symm_apply (s i)
  rw [hq] at hp
  exact ((ofPerfectInfoGame t).payoff_toOwnedExtensive q p).trans hp.symm

/-- The embedded pure profile of a deterministic backward-induction tree
profile is a Nash equilibrium of its extensive form's strategic game.

Source: von Stengel, <https://doi.org/10.1017/CBO9780511800481.005>.
Background: §3.8, ‘Subgame Perfect Equilibria’. -/
theorem isNash_toOwnedExtensive_of_deterministic_backwardInduction [Finite ι] [DecidableEq ι]
    {t : PerfectInfoGame ι} (s : t.Profile) (hs : s.IsBackwardInduction) :
    (ofPerfectInfoGame t).toOwnedExtensive.toStrategicGame.IsNash
      (fun i => (ofPerfectInfoGame t).ownedStrategyEquiv i (ofProfile s i)) := by
  apply isNash_toOwnedExtensive_of_backwardInduction
  exact (isBackwardInduction_ofPerfectInfoGame_iff _).mpr (by rwa [toProfile_ofProfile])

end PerfectInfoChanceGame
end MathlibExt.GameTheory
