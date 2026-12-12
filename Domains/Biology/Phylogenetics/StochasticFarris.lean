/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.JukesCantor

/-!
# The stochastic Farris transform

The transform extends the shorter weighted root-to-leaf paths to the height of a selected
longest path. Applied to sequence observations, the extension adds independent Jukes–Cantor
noise to each leaf, locus, and site; one realization of the transform is addition modulo four.

Source: G. Dasarathy, E. Mossel, R. Nowak and S. Roch, *Coalescent-based species tree estimation:
a stochastic Farris transform*, arXiv:1707.04300v1, Definition 5 and the display following it.
-/

@[expose] public noncomputable section

open MathlibExt.Biology.Phylogenetics.JukesCantor
open scoped BigOperators

namespace Domains.Biology.Phylogenetics.StochasticFarris

/-- An alignment of `m` loci, `k` sites per locus, and `n` sampled leaves, with the four
nucleotide symbols numbered modulo four.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1, aligned data notation. -/
abbrev Alignment (m k n : ℕ) := Fin m → Fin k → Fin n → Fin 4

/-- The extension of leaf `x` to the weighted path length of leaf `anchor`, expressed in
expected substitutions per site.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5. -/
def offset {n : ℕ} (height : Fin n → ℝ) (anchor x : Fin n) : ℝ :=
  height anchor - height x

/-- The probability of one additive increment modulo four: at zero it is `1 - p(ℓ)`, and at
each nonzero increment it is `p(ℓ) / 3`, where `p(ℓ) = 3/4 * (1 - exp(-4ℓ/3))`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5. -/
def incrementMass (ℓ : ℝ) (ε : Fin 4) : ℝ := jcProb 1 ℓ 0 ε

/-- The mass of an increment array: independent increments over all loci, sites, and leaves,
with the increment at leaf `x` using the supplied extension `ℓ x`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5; finite product of the independent masses. -/
def noiseMass {m k n : ℕ} (ℓ : Fin n → ℝ) (ε : Alignment m k n) : ℝ :=
  ∏ i, ∏ j, ∏ x, incrementMass (ℓ x) (ε i j x)

/-- Apply the stochastic Farris transform for a fixed set of increments by adding modulo
four at each locus, site, and leaf. The random increments have mass `noiseMass`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5. -/
def addNoise {m k n : ℕ} (observed ε : Alignment m k n) : Alignment m k n :=
  fun i j x => observed i j x + ε i j x

/-- Extending each weighted leaf path by its offset gives the common height of the selected
leaf, regardless of the original path length.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
algebraic consequence of the leaf extension in §3.2, derived here. -/
theorem height_add_offset {n : ℕ} (height : Fin n → ℝ) (anchor x : Fin n) :
    height x + offset height anchor x = height anchor := by
  simp [offset]

/-- If the selected leaf has maximal weighted height, every noise length is nonnegative.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
algebraic consequence of the maximal-height choice in Definition 5, derived here. -/
theorem offset_nonneg {n : ℕ} {height : Fin n → ℝ} {anchor : Fin n}
    (h : ∀ x, height x ≤ height anchor) (x : Fin n) : 0 ≤ offset height anchor x :=
  sub_nonneg.mpr (h x)

/-- Each increment mass is nonnegative for a nonnegative extension length.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5; derived here from Jukes–Cantor nonnegativity. -/
theorem incrementMass_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : Fin 4) :
    0 ≤ incrementMass ℓ ε :=
  jcProb_nonneg (by simpa using hℓ) 0 ε

/-- The four increment probabilities sum to one.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5; derived here from the Jukes–Cantor row sum. -/
theorem sum_incrementMass (ℓ : ℝ) : ∑ ε, incrementMass ℓ ε = 1 :=
  sum_jcProb 1 ℓ 0

/-- Extending a leaf's own path to its own height adds no noise at that leaf.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5; zero extension case derived here. -/
theorem incrementMass_anchor {n : ℕ} (height : Fin n → ℝ) (anchor : Fin n) (ε : Fin 4) :
    incrementMass (offset height anchor anchor) ε = if ε = 0 then 1 else 0 := by
  simp [incrementMass, offset, jcProb_zero, eq_comm]

/-- If the original symbol is `a`, the probability of landing at `b` is the mass of the
unique increment `b - a` modulo four. This equals the Jukes–Cantor transition from `a` to `b`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, Definition 5; the modular representation is verified here. -/
theorem incrementMass_sub (ℓ : ℝ) (a b : Fin 4) :
    incrementMass ℓ (b - a) = jcProb 1 ℓ a b := by
  by_cases hab : a = b
  · subst b
    simp [incrementMass, jcProb]
  · have hba : (0 : Fin 4) ≠ b - a := by
      intro h
      exact hab (sub_eq_zero.mp h.symm).symm
    simp [incrementMass, jcProb, hab, hba]

/-- Independent modulo-four noise of length `ℓ` on a terminal edge of length `t` gives
exactly the transition probability of an edge of length `t + ℓ`. This is the leaf-extension
identity following Definition 5 in arXiv:1707.04300v1.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§3.2, display after Definition 5; derived here via Chapman–Kolmogorov. -/
theorem append_transition (t ℓ : ℝ) (i j : Fin 4) :
    (∑ a, jcProb 1 t i a * incrementMass ℓ (j - a)) = jcProb 1 (t + ℓ) i j := by
  simpa only [incrementMass_sub] using sum_jcProb_mul_jcProb 1 t ℓ i j

end Domains.Biology.Phylogenetics.StochasticFarris
