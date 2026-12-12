/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp

/-!
# The hypercube virus–CTL network and its nested reduction

With `n` epitopes, a viral variant is a binary string in `{0,1}^n`: a `1` at position `j`
means escape from the CTL response to epitope `j`. The `2^n` variants sit on the hypercube
`Q_n`, two of them adjacent when they differ in one position, and variant `i` is attacked by
the responses in its susceptible set `Λ i`, the positions where it carries a `0`. The
dynamics are those of the general virus–CTL network of
`WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted` with the killing rates
`a i j = a j · [j ∈ Λ i]`.

This module fixes that specialization and the quantities of the page's theorem: the uniform
cost of an escape mutation, the immunodominance thresholds `s`, the nested indexing of the
`n + 1` variants on the escape path, and the thresholds `Q k`.

## Main definitions

* `Variant n`: the binary strings, and `susceptible v`, `escapeCount v`, `hammingDist`.
* `hypercubeParams`: the parameters of the general model for a hypercube network.
* `IsUniformCost`, `IsStrictHierarchy`: the page's two standing hypotheses.
* `nestedVariant`, `threshold`: the escape path `Λ i = {i, …, n}` and the thresholds `Q k`.
* `IsSubcubeCycle`, `alternatingSum`: the cycle hypothesis of the page's first clause.

## Main results

* `susceptible_zero`: the wild type is susceptible to every response.
* `escapeCount_le`: a variant has at most `n` escape mutations.
* `threshold_zero`, `threshold_monotone`: `Q 0 = 1`, and the thresholds increase when the
  hierarchy is strict and the reproduction numbers positive.
* `nestedVariant_susceptible`: the escape path has `Λ i = {i, …, n}`.

The page's two theorems are stated in
`WantedExt.Biology.Epidemiology.HypercubeVirusCTLNestedWanted`.

## References

* Cameron J. Browne and Hal L. Smith, "Dynamics of virus and immune response in multi-epitope
  network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
  <https://doi.org/10.1007/s00285-018-1224-z>; numbering as in arXiv:1705.01188v2, Section 5
  (the binary-sequence model, the cycle obstruction and the uniform-cost reduction).
-/

open Finset Set

open WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted (State Params)

@[expose] public section

namespace Domains.Biology.Epidemiology.HypercubeVirusCTLNested

/-- **A viral variant** on `n` epitopes: a binary string, with `true` at position `j`
meaning escape from the response to epitope `j`. -/
abbrev Variant (n : ℕ) := Fin n → Bool

/-- **The susceptible set** `Λ v` of a variant: the epitopes it has not escaped.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5
(numbering as in arXiv:1705.01188v2). -/
def susceptible {n : ℕ} (v : Variant n) : Finset (Fin n) :=
  Finset.univ.filter fun j => v j = false

/-- **The number of escape mutations** of a variant. -/
def escapeCount {n : ℕ} (v : Variant n) : ℕ :=
  (Finset.univ.filter fun j => v j = true).card

/-- **The Hamming distance** between two variants, the graph distance on the hypercube. -/
def hammingDist {n : ℕ} (u v : Variant n) : ℕ :=
  (Finset.univ.filter fun j => u j ≠ v j).card

/-- **The wild type**, which has escaped nothing. -/
def wildType (n : ℕ) : Variant n := fun _ => false

/-- **The parameters of a hypercube network**: the general model's killing rates specialize
to `a i j = a j` when variant `i` is susceptible at epitope `j`, and `0` otherwise.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5
(numbering as in arXiv:1705.01188v2); the page records this as the general network with
`a i j = a j · [j ∈ Λ i]`. -/
noncomputable def hypercubeParams {m n : ℕ} (variant : Fin m → Variant n) (R : Fin m → ℝ)
    (a : Fin n → ℝ) (γ : Fin m → ℝ) (σ ρ : Fin n → ℝ) : Params m n where
  R := R
  a := fun i j => if j ∈ susceptible (variant i) then a j else 0
  γ := γ
  σ := σ
  ρ := ρ

/-- **The immunodominance threshold** `s j = ρ j / a j`, the reciprocal of the
immunodominance `a j / ρ j`.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5
(numbering as in arXiv:1705.01188v2). -/
noncomputable def immunodominanceThreshold {n : ℕ} (a ρ : Fin n → ℝ) (j : Fin n) : ℝ :=
  ρ j / a j

/-- **Uniform fitness costs**: every escape mutation multiplies the reproduction number by
the same factor `f ∈ (0,1)`, so a variant with `p` escapes has `R = f^p R₁`.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5, the
hypothesis of the uniform-cost theorem (numbering as in arXiv:1705.01188v2). -/
def IsUniformCost {m n : ℕ} (variant : Fin m → Variant n) (R : Fin m → ℝ) (f R₁ : ℝ) :
    Prop :=
  f ∈ Ioo (0 : ℝ) 1 ∧ ∀ i, R i = f ^ escapeCount (variant i) * R₁

/-- **A strict immunodominance hierarchy** `s 1 < s 2 < ⋯ < s n`.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5
(numbering as in arXiv:1705.01188v2). -/
def IsStrictHierarchy {n : ℕ} (s : Fin n → ℝ) : Prop := StrictMono s

/-- **The variant on the escape path** that has escaped the `i` most dominant responses, so
that its susceptible set is `{i, …, n - 1}`.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5, the
nested indexing (numbering as in arXiv:1705.01188v2). -/
def nestedVariant (n : ℕ) (i : ℕ) : Variant n := fun j => decide ((j : ℕ) < i)

/-- **The thresholds** `Q 0 = 1` and `Q k = Q (k-1) + (s k - s (k-1)) R k`, with `s 0 = 0`.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5, the
recursion of the uniform-cost theorem (numbering as in arXiv:1705.01188v2). -/
noncomputable def threshold (s R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => threshold s R k + (s (k + 1) - s k) * R (k + 1)

/-- **A cycle spanning a subcube**: an injective list of `2 ^ d` variants, consecutive ones
adjacent on the hypercube, whose vertex set is the set of variants agreeing with a fixed
variant outside a set of `d` free positions.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5, the
cycle obstruction, as the page restates it (numbering as in arXiv:1705.01188v2). -/
def IsSubcubeCycle {n : ℕ} (d : ℕ) (free : Finset (Fin n)) (base : Variant n)
    (c : Fin (2 ^ d) → Variant n) : Prop :=
  2 ≤ d ∧ free.card = d ∧ Function.Injective c ∧
    (∀ k : Fin (2 ^ d), hammingDist (c k) (c (k + 1)) = 1) ∧
    (∀ v : Variant n, (∀ j ∉ free, v j = base j) ↔ ∃ k, c k = v)

/-- **The alternating sum** of the reproduction numbers around a cycle, signed by the
parity of the distance to the wild type.

Source: C. J. Browne and H. L. Smith, *J. Math. Biol.* 77 (2018), 1833–1870, Section 5
(numbering as in arXiv:1705.01188v2). -/
noncomputable def alternatingSum {m n d : ℕ} (variant : Fin m → Variant n) (R : Fin m → ℝ)
    (idx : Fin (2 ^ d) → Fin m) : ℝ :=
  ∑ k : Fin (2 ^ d),
    (-1 : ℝ) ^ hammingDist (variant (idx k)) (wildType n) * R (idx k)

/-- **The wild type is susceptible to every response.** -/
@[simp] theorem susceptible_wildType (n : ℕ) : susceptible (wildType n) = Finset.univ := by
  ext j
  simp [susceptible, wildType]

/-- **The wild type has no escape mutations.** -/
@[simp] theorem escapeCount_wildType (n : ℕ) : escapeCount (wildType n) = 0 := by
  simp [escapeCount, wildType]

/-- **A variant has at most `n` escape mutations.** -/
theorem escapeCount_le {n : ℕ} (v : Variant n) : escapeCount v ≤ n := by
  simpa [escapeCount] using (Finset.card_filter_le Finset.univ fun j => v j = true)

/-- **The susceptible set and the escapes partition the epitopes.** -/
theorem card_susceptible_add_escapeCount {n : ℕ} (v : Variant n) :
    (susceptible v).card + escapeCount v = n := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => v j = false)
      (Finset.univ.filter fun j : Fin n => v j = true) := by
    refine Finset.disjoint_filter.mpr fun j _ hj => ?_
    simp [hj]
  have hunion : (Finset.univ.filter fun j : Fin n => v j = false) ∪
      (Finset.univ.filter fun j : Fin n => v j = true) = Finset.univ := by
    ext j
    cases h : v j <;> simp [h]
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion] at this
  simpa [susceptible, escapeCount] using this.symm

/-- **The escape path has the nested susceptible sets** `Λ i = {i, …, n - 1}`. -/
theorem nestedVariant_susceptible (n i : ℕ) :
    susceptible (nestedVariant n i) = Finset.univ.filter fun j : Fin n => i ≤ (j : ℕ) := by
  ext j
  simp [susceptible, nestedVariant]

/-- **The first threshold is `1`.** -/
@[simp] theorem threshold_zero (s R : ℕ → ℝ) : threshold s R 0 = 1 := rfl

/-- **The recursion of the thresholds.** -/
theorem threshold_succ (s R : ℕ → ℝ) (k : ℕ) :
    threshold s R (k + 1) = threshold s R k + (s (k + 1) - s k) * R (k + 1) := rfl

/-- **The thresholds increase** when the hierarchy is strictly increasing and the
reproduction numbers are positive. -/
theorem threshold_lt_succ {s R : ℕ → ℝ} (hs : ∀ k, s k < s (k + 1))
    (hR : ∀ k, 0 < R k) (k : ℕ) : threshold s R k < threshold s R (k + 1) := by
  rw [threshold_succ]
  have h1 : 0 < s (k + 1) - s k := sub_pos.mpr (hs k)
  nlinarith [hR (k + 1)]

/-- **The thresholds are increasing** in the same situation. -/
theorem threshold_strictMono {s R : ℕ → ℝ} (hs : ∀ k, s k < s (k + 1))
    (hR : ∀ k, 0 < R k) : StrictMono (threshold s R) :=
  strictMono_nat_of_lt_succ (threshold_lt_succ hs hR)

end Domains.Biology.Epidemiology.HypercubeVirusCTLNested
