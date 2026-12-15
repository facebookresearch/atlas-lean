/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Data.Fintype.Perm

/-! # Semirandom and smoothed Boolean constraint satisfaction -/

public section

noncomputable section

open BooleanCube Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Cslib.Complexity.BooleanCSP

/-- An ordered `k`-tuple of distinct variables among `n` variables. -/
abbrev Scope (n k : ℕ) := Fin k ↪ Fin n

/-- A Boolean CSP on `n` variables with `m` occurrences of a fixed `k`-ary predicate.
The scopes may repeat across different occurrences, but variables in a scope are distinct.
In the sign pattern, `true` means multiplication by $+1$ and `false` by $-1$.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for
Boolean CSP Refutation* (Definition 1.1, arXiv version pp. 2–3)][guruswami2022smoothed]. -/
structure Instance (n k m : ℕ) where
  /-- The scope of each constraint occurrence. -/
  scopes : Fin m → Scope n k
  /-- The signs of the literals, indexed by occurrence and position. -/
  signs : Fin m → BoolCube k

variable {n k m : ℕ}

/-- The inputs to the predicate at occurrence `c`, after applying the signs. -/
@[expose] def Instance.inputs (I : Instance n k m) (x : BoolCube n) (c : Fin m) : BoolCube k :=
  fun i ↦ if I.signs c i then x (I.scopes c i) else !(x (I.scopes c i))

/-- The fraction of constraints satisfied by an assignment. For `m = 0` it is zero by totalized
real division. -/
@[expose] def Instance.score (I : Instance n k m) (P : BoolCube k → Bool) (x : BoolCube n) : ℝ :=
  (∑ c : Fin m, if P (I.inputs x c) then (1 : ℝ) else 0) / (m : ℝ)

/-- The maximum fraction of satisfied constraints over all Boolean assignments. -/
@[expose] def Instance.value (I : Instance n k m) (P : BoolCube k → Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (I.score P)

/-- The score of any assignment is bounded above by the instance value. -/
theorem Instance.score_le_value (I : Instance n k m) (P : BoolCube k → Bool) (x : BoolCube n) :
    I.score P x ≤ I.value P :=
  Finset.le_sup' (I.score P) (Finset.mem_univ x)

private def productLaw {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF α) : PMF (ι → α) :=
  PMF.ofFintype (fun x ↦ ∏ i, p i (x i)) (by
    have hs (i : ι) : ∑ a, p i a = 1 := by
      simpa only [tsum_fintype] using (p i).tsum_coe
    rw [← Fintype.prod_sum]
    simp only [hs, Finset.prod_const_one])

/-- **Semirandom Boolean CSP.** Fix the scopes and draw an independent fair sign at each
position of every occurrence.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for
Boolean CSP Refutation* (Definition 1.1, arXiv version p. 3)][guruswami2022smoothed]. -/
def semirandom (scopes : Fin m → Scope n k) : PMF (Instance n k m) :=
  (productLaw (fun _ : Fin m × Fin k ↦ PMF.uniformFintype Bool)).map
    (fun signs ↦ ⟨scopes, fun c i ↦ signs (c, i)⟩)

/-- **Fully random Boolean CSP.** Draw the scope array uniformly (independent ordered scopes,
with replacement between occurrences), then draw independent fair signs at all positions.
The space of scope arrays must be nonempty; this always holds for zero occurrences.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for
Boolean CSP Refutation* (Definition 1.1, arXiv version p. 2)][guruswami2022smoothed]. -/
def fullyRandom (n k m : ℕ) [Nonempty (Fin m → Scope n k)] : PMF (Instance n k m) :=
  (PMF.uniformFintype (Fin m → Scope n k)).bind semirandom

/-- A rerandomization probability in $[0,1]$. -/
abbrev ResetProbability := {p : ℝ≥0 // p ≤ 1}

/-- Reset an input sign to a fair sign with probability `p`; otherwise keep it. The other
sign has mass `p / 2` and the original sign has mass `1 - p / 2`. -/
@[expose] def resetSign (p : ResetProbability) (sign : Bool) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b = sign then ↑(1 - p.val / 2 : ℝ≥0) else ↑(p.val / 2)) (by
    have h : p.val / 2 ≤ 1 := (div_le_self (zero_le : (0 : ℝ≥0) ≤ p.val) (by norm_num)).trans p.prop
    have hs : ((1 - p.val / 2 : ℝ≥0) : ℝ≥0∞) + (↑(p.val / 2) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le h, ENNReal.coe_one]
    cases sign <;> simpa [add_comm] using hs)

private theorem resetSign_one (b : Bool) :
    resetSign ⟨1, le_rfl⟩ b = PMF.uniformFintype Bool := by
  ext c
  cases b <;> cases c <;> norm_num [resetSign, PMF.uniformFintype_apply]

/-- **Smoothed Boolean CSP.** Keep an arbitrary instance's scopes and rerandomize its signs
independently for each occurrence and position, using the supplied probabilities. Equivalently,
each sign flips independently with half its rerandomization probability.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for Boolean
CSP Refutation* (Definition 7.1 and Remark 7.2, arXiv version p. 41)][guruswami2022smoothed]. -/
def smoothed (I : Instance n k m) (p : Fin m → Fin k → ResetProbability) : PMF (Instance n k m) :=
  (productLaw (fun a : Fin m × Fin k ↦ resetSign (p a.1 a.2) (I.signs a.1 a.2))).map
    (fun signs ↦ ⟨I.scopes, fun c i ↦ signs (c, i)⟩)

/-- Full rerandomization recovers the semirandom law, independently of the original signs. -/
theorem smoothed_all_one (I : Instance n k m) :
    smoothed I (fun _ _ ↦ ⟨1, le_rfl⟩) = semirandom I.scopes := by
  unfold smoothed semirandom
  simp only [resetSign_one]

/-- **Refutation algorithm.** Its scalar output is in $[0,1]$ and upper-bounds the optimal
value on every input. This interface specifies the guarantee, not a runtime bound.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for
Boolean CSP Refutation* (Definition 1.2, arXiv version p. 3)][guruswami2022smoothed]. -/
structure RefutationAlgorithm (P : BoolCube k → Bool) where
  /-- The upper bound output on each input instance. -/
  bound {n m : ℕ} : Instance n k m → Set.Icc (0 : ℝ) 1
  /-- The output bound is valid for every input, not only a draw from the instance law. -/
  sound {n m : ℕ} (I : Instance n k m) : I.value P ≤ (bound I).val

/-- The probabilities of the events tend to one along the distribution family. -/
def WithHighProbability {α : ℕ → Type*} (D : (n : ℕ) → PMF (α n))
    (event : (n : ℕ) → Set (α n)) : Prop :=
  Tendsto (fun n ↦ (D n).toOuterMeasure (event n)) atTop (𝓝 1)

variable {P : BoolCube k → Bool} {counts : ℕ → ℕ}

/-- The output is strictly below one with high probability. -/
def RefutationAlgorithm.WeaklyRefutes (A : RefutationAlgorithm P)
    (D : (n : ℕ) → PMF (Instance n k (counts n))) : Prop :=
  WithHighProbability D (fun _ ↦ {I | (A.bound I).val < 1})

/-- **Strong refutation.** There is one positive constant gap below one for which the output
is strictly below that threshold with high probability as the number of variables grows.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for
Boolean CSP Refutation* (Definition 1.2, arXiv version p. 3)][guruswami2022smoothed]. -/
def RefutationAlgorithm.StronglyRefutes (A : RefutationAlgorithm P)
    (D : (n : ℕ) → PMF (Instance n k (counts n))) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ WithHighProbability D (fun _ ↦ {I | (A.bound I).val < 1 - δ})

/-- The positive tolerance `ε` bounds the gap above the optimum, strictly, with high
probability. -/
def RefutationAlgorithm.TightlyRefutes (A : RefutationAlgorithm P)
    (D : (n : ℕ) → PMF (Instance n k (counts n))) (ε : ℝ) : Prop :=
  0 < ε ∧ WithHighProbability D (fun _ ↦ {I | (A.bound I).val < I.value P + ε})

/-- Tight refutation with arbitrarily small tolerance uses a family of algorithms indexed by
`ε`, with the tight-refutation guarantee at every positive `ε`. -/
def ArbitrarilyTightlyRefutes (A : ℝ → RefutationAlgorithm P)
    (D : (n : ℕ) → PMF (Instance n k (counts n))) : Prop :=
  ∀ ε > 0, (A ε).TightlyRefutes D ε

/-- **`t`-wise uniform law.** Every nonempty parity character of order at most `t` has
expectation zero; the empty character is excluded because its expectation is one.

Source: [V. Guruswami, P. K. Kothari and P. Manohar, *Algorithms and Certificates for
Boolean CSP Refutation* (Definition 7.3, arXiv version p. 41)][guruswami2022smoothed]. -/
def IsTWiseUniform (t : ℕ) (μ : PMF (BoolCube k)) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S.card ≤ t →
    ∑ z : BoolCube k, (μ z).toReal * cubeChi k S z = 0

/-- The least order at most `k` for which no uniform law of that order is supported on
satisfying inputs. The least-element specification does not assign a value when no such
order exists (as for the constant true predicate). -/
def IsDegreeOfUniformity (P : BoolCube k → Bool) (t : ℕ) : Prop :=
  IsLeast {j | j ≤ k ∧ ¬ ∃ μ : PMF (BoolCube k),
    IsTWiseUniform j μ ∧ μ.support ⊆ {z | P z = true}} t

/-- The predicate for `k`-SAT: at least one of the signed inputs is positive. -/
def satPredicate (z : BoolCube k) : Bool := decide (∃ i, z i = true)

end Cslib.Complexity.BooleanCSP
