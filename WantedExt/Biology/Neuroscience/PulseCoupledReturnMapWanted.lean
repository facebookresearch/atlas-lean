/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted

open WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted

def firingSection {N K : ℕ} (part : Fin N → Fin K) (c₀ : Fin K) : Set (Fin N → ℝ) :=
  {φ | (∀ i, part i = c₀ → φ i = 0) ∧
    (∀ i, part i ≠ c₀ → φ i ∈ Set.Ioo 0 1) ∧
    (∀ i j, φ i = φ j ↔ part i = part j)}

noncomputable def returnMap {N : ℕ} (f g : ℝ → ℝ) (s : ℕ → ℝ) (K : ℕ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  (fire (N := N) f g s)^[K]

def noAbsorptionSet {N K : ℕ} (f g : ℝ → ℝ) (s : ℕ → ℝ)
    (part : Fin N → Fin K) (c₀ : Fin K) : Set (Fin N → ℝ) :=
  {φ ∈ firingSection part c₀ |
    ∀ t : ℕ, 1 ≤ t → t ≤ K →
      Set.ncard (Set.range ((fire (N := N) f g s)^[t] φ)) = K}

/-- **The return map is injective.** Let `N ≥ 2`, let `f` and `g` satisfy the state-function
hypotheses (`StateFunction`), and let the group pulse strengths satisfy `s k > 0` for every
group size `k ≥ 1`. Fix a partition of the `N` oscillators into `K ≥ 2` classes, given by a
surjective `part : Fin N → Fin K` (surjectivity says every class is nonempty), and one class
`c₀` of it. Let `Z = firingSection part c₀` be the set of configurations whose groups are
exactly these classes and whose oscillators in `c₀` have phase `0` (so the other `K - 1` groups
have phases in `(0, 1)`, pairwise distinct). Let `D = noAbsorptionSet f g s part c₀` be the set
of `φ ∈ Z` such that each of the next `K` firings still has `K` groups, that is, no absorption
occurs. Then the return map `R = returnMap f g s K = fire^[K]` maps `D` into `Z` (each group
fires once, `c₀` last), and `R` is injective on `D`.

Source: R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological
oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662, Sections 3.1–3.2 and 3.5, the return map
(3.8) and its injectivity in the proof of Theorem 3.1. -/
theorem_wanted mapsTo_injOn_returnMap {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (f g : ℝ → ℝ) (hfg : StateFunction f g)
    (s : ℕ → ℝ) (hs : ∀ k, 1 ≤ k → 0 < s k)
    (part : Fin N → Fin K) (hsurj : Function.Surjective part) (c₀ : Fin K) :
    Set.MapsTo (returnMap (N := N) f g s K)
      (noAbsorptionSet f g s part c₀) (firingSection part c₀) ∧
    Set.InjOn (returnMap (N := N) f g s K)
      (noAbsorptionSet f g s part c₀)

end WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted
