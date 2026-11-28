/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The genealogy of a generation of a planar Galton–Watson tree

Draw a Galton–Watson tree with offspring law `ν` in the plane, the children of each individual
from left to right, starting from one individual (the root). Fix a depth `T`. The individuals of
generation `T` are the *tips*; each tip is kept independently with probability `keep true`
(`keep = PMF.pure true` keeps them all; another law of `keep` is Bernoulli sampling). Read the
kept tips from left to right. For consecutive kept tips, `H` is the number of generations back to
their most recent common ancestor. The genealogy of the kept tips is the list of node depths
`[T, H₁, …, H_{K-1}]` of their reduced tree, where `K ≥ 1` is the number of kept tips and the
first entry `T` is the depth of the root (the convention `H₀ = T`), or the empty list when no tip
is kept.

`genealogy ν keep T` is the law of this list. It is defined, like the generation laws
`GaltonWatson.law`, by recursion on `T` and without a path space, by the branching property at
the root: the root has `ξ ∼ ν` children, each the root of an independent tree of depth `T`; the
kept tips of the whole tree are those of the children's trees, in the children's order; two of
them in the same child's tree coalesce as they do there, and two consecutive ones in different
children's trees coalesce at the root, `T + 1` generations back. So the list at depth `T + 1` is
the concatenation of the children's lists, each with its first entry `T` replaced by `T + 1`
(`concatPow`).

## Main definitions

* `concatPow g d k`: the law of `L₁' ++ ⋯ ++ L_k'` for independent `L₁, …, L_k` with law `g`,
  where `L'` is `L` with its first entry replaced by `d`.
* `genealogy ν keep T`: the law of the genealogy of the kept tips of generation `T`.

## Main results

* `genealogy_support`: a genealogy of depth `T` is empty or has the form `T :: xs` with every
  `x ∈ xs` in `[1, T]`.
* `law_succ_eq_bind_convPow`: the branching property at the root, `Z_{n+1}` is the sum of `ξ`
  independent copies of `Z_n`: `law ν (n + 1) = ν.bind (convPow (law ν n))`.
* `toMeasure_map_length_genealogy`: when every tip is kept, the number of entries of the genealogy
  of depth `T`, which is the number of tips, has the generation-size law `law ν T`.

## References

* A. Lambert and L. Popovic, *The coalescent point process of branching trees*, Ann. Appl.
  Probab. 23 (2013), 99–144, Section 2.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer (1972), ch. I.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.GaltonWatson

/-- `concatPow g d k` is the law of `L₁' ++ ⋯ ++ L_k'`, where `L₁, …, L_k` are independent with
law `g` and `L'` is `L` with its first entry (if any) replaced by `d`. -/
noncomputable def concatPow (g : PMF (List ℕ)) (d : ℕ) : ℕ → PMF (List ℕ)
  | 0 => PMF.pure []
  | k + 1 => g.bind fun a => (concatPow g d k).map fun b => a.modifyHead (fun _ => d) ++ b

/-- The law of the genealogy of the kept tips of generation `T` of a planar Galton–Watson tree
with offspring law `ν`, started from one individual, each tip being kept independently with law
`keep` (`true` means kept). The genealogy is the empty list when no tip is kept, and otherwise the
list `[T, H₁, …, H_{K-1}]`, where `K` is the number of kept tips, read from left to right, and
`H_i` is the number of generations back to the most recent common ancestor of the `i - 1`-th and
the `i`-th kept tip. At depth `0` the root is the only tip. At depth `T + 1` the root has `k`
children with probability `ν k`, each the root of an independent tree of depth `T`, and the list is
the concatenation of their lists, each with its first entry replaced by `T + 1`: consecutive kept
tips in different children's trees coalesce at the root. -/
noncomputable def genealogy (ν : PMF ℕ) (keep : PMF Bool) : ℕ → PMF (List ℕ)
  | 0 => keep.map fun b => if b then [0] else []
  | T + 1 => ν.bind (concatPow (genealogy ν keep T) (T + 1))

variable {ν : PMF ℕ} {keep : PMF Bool}

theorem concatPow_zero (g : PMF (List ℕ)) (d : ℕ) : concatPow g d 0 = PMF.pure [] := rfl

theorem concatPow_succ (g : PMF (List ℕ)) (d k : ℕ) :
    concatPow g d (k + 1) =
      g.bind fun a => (concatPow g d k).map fun b => a.modifyHead (fun _ => d) ++ b := rfl

theorem genealogy_zero : genealogy ν keep 0 = keep.map fun b => if b then [0] else [] := rfl

theorem genealogy_succ (T : ℕ) :
    genealogy ν keep (T + 1) = ν.bind (concatPow (genealogy ν keep T) (T + 1)) := rfl

/-! ### Shape of the genealogy -/

/-- A concatenation of genealogies of depth `T` with first entries replaced by `T + 1` is empty or
has the form `(T + 1) :: xs` with every `x ∈ xs` in `[1, T + 1]`. -/
theorem concatPow_support {g : PMF (List ℕ)} {T : ℕ}
    (hg : ∀ τ ∈ g.support, τ = [] ∨ ∃ xs, τ = T :: xs ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T) (k : ℕ) :
    ∀ τ ∈ (concatPow g (T + 1) k).support,
      τ = [] ∨ ∃ xs, τ = (T + 1) :: xs ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T + 1 := by
  induction k with
  | zero =>
    intro τ hτ
    simp only [concatPow_zero, PMF.support_pure, Set.mem_singleton_iff] at hτ
    exact Or.inl hτ
  | succ k ih =>
    intro τ hτ
    rw [concatPow_succ, PMF.mem_support_bind_iff] at hτ
    obtain ⟨a, ha, hτ⟩ := hτ
    rw [PMF.support_map, Set.mem_image] at hτ
    obtain ⟨b, hb, rfl⟩ := hτ
    have hb' : ∀ x ∈ b, 1 ≤ x ∧ x ≤ T + 1 := by
      rcases ih b hb with rfl | ⟨ys, rfl, hys⟩
      · simp
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, le_rfl⟩
        · exact hys x hx
    rcases hg a ha with rfl | ⟨xs, rfl, hxs⟩
    · simpa using ih b hb
    · refine Or.inr ⟨xs ++ b, by simp, fun x hx => ?_⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hxs x hx).1, (hxs x hx).2.trans (Nat.le_succ T)⟩
      · exact hb' x hx

/-- A genealogy of depth `T` is empty or has the form `T :: xs` with every `x ∈ xs` in `[1, T]`:
coalescence times of tips of generation `T` lie between `1` and `T`. -/
theorem genealogy_support (T : ℕ) :
    ∀ τ ∈ (genealogy ν keep T).support,
      τ = [] ∨ ∃ xs, τ = T :: xs ∧ ∀ x ∈ xs, 1 ≤ x ∧ x ≤ T := by
  induction T with
  | zero =>
    intro τ hτ
    rw [genealogy_zero, PMF.support_map, Set.mem_image] at hτ
    obtain ⟨b, -, rfl⟩ := hτ
    cases b
    · exact Or.inl rfl
    · exact Or.inr ⟨[], rfl, by simp⟩
  | succ T ih =>
    intro τ hτ
    rw [genealogy_succ, PMF.mem_support_bind_iff] at hτ
    obtain ⟨k, -, hτ⟩ := hτ
    exact concatPow_support ih k τ hτ

/-! ### The branching property of the generation laws at the root -/

private lemma measurable_nat {f : ℕ → ℝ≥0∞} : Measurable f := measurable_from_nat

/-- On `ℕ`, binding a convolution through a kernel that turns sums into convolutions gives the
convolution of the bound measures. -/
private lemma bind_conv (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (κ : ℕ → Measure ℕ) [∀ a, IsProbabilityMeasure (κ a)]
    (hκ : ∀ a b, κ (a + b) = κ a ∗ κ b) :
    (μ₁ ∗ μ₂).bind κ = μ₁.bind κ ∗ μ₂.bind κ := by
  have hκm : Measurable κ := measurable_from_nat
  have : IsProbabilityMeasure (μ₂.bind κ) :=
    isProbabilityMeasure_bind hκm.aemeasurable (ae_of_all _ fun _ => inferInstance)
  rw [Measure.ext_iff_singleton]
  intro n
  have hind : Measurable (({n} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞)) := measurable_from_nat
  have hconv : ∀ (ρ₁ ρ₂ : Measure ℕ) [SFinite ρ₂], (ρ₁ ∗ ρ₂) {n} =
      ∫⁻ x, ∫⁻ y, ({n} : Set ℕ).indicator 1 (x + y) ∂ρ₂ ∂ρ₁ := by
    intro ρ₁ ρ₂ _
    rw [← lintegral_indicator_one (measurableSet_singleton n), Measure.lintegral_conv hind]
  rw [Measure.bind_apply (measurableSet_singleton n) hκm.aemeasurable,
    Measure.lintegral_conv measurable_nat, hconv,
    Measure.lintegral_bind hκm.aemeasurable measurable_nat.aemeasurable]
  simp_rw [hκ, hconv, Measure.lintegral_bind hκm.aemeasurable measurable_nat.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact lintegral_lintegral_swap (measurable_of_countable _).aemeasurable

private lemma bind_convPow (μ ν : Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) :
    (Measure.convPow μ k).bind (Measure.convPow ν) =
      Measure.convPow (μ.bind (Measure.convPow ν)) k := by
  have hκm : Measurable (Measure.convPow ν) := measurable_from_nat
  have : ∀ a, IsProbabilityMeasure (Measure.convPow ν a) := Measure.isProbabilityMeasure_convPow
  induction k with
  | zero => simp [Measure.convPow_zero, Measure.dirac_bind hκm]
  | succ k ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := μ) k
    rw [Measure.convPow_succ, bind_conv _ _ _ (fun a b => Measure.convPow_add a b), ih,
      Measure.convPow_succ]

private lemma convPow_dirac_one (k : ℕ) :
    Measure.convPow (Measure.dirac (1 : ℕ)) k = Measure.dirac k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Measure.convPow_succ, ih, Measure.conv_dirac, Measure.map_dirac]

/-- **Branching property at the root.** The generation `n + 1` of a Galton–Watson process
started from one individual consists of the generation-`n` descendants of the root's `ξ ∼ ν`
children, which are independent copies of `Z_n`: `law ν (n + 1)` is `ν`-mixture of the
convolution powers of `law ν n`. -/
theorem law_succ_eq_bind_convPow (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    law ν (n + 1) = ν.bind (Measure.convPow (law ν n)) := by
  have hm : ∀ ρ : Measure ℕ, Measurable (Measure.convPow ρ) := fun _ => measurable_from_nat
  induction n with
  | zero =>
    have h1 : Measure.convPow (Measure.dirac (1 : ℕ)) = Measure.dirac := funext convPow_dirac_one
    change (Measure.dirac 1).bind (Measure.convPow ν) = ν.bind (Measure.convPow (Measure.dirac 1))
    rw [Measure.dirac_bind (hm ν), Measure.convPow_one, h1, Measure.bind_dirac]
  | succ n ih =>
    calc law ν (n + 1 + 1) = (ν.bind (Measure.convPow (law ν n))).bind (Measure.convPow ν) := by
          rw [← ih]; rfl
      _ = ν.bind fun a => (Measure.convPow (law ν n) a).bind (Measure.convPow ν) :=
          Measure.bind_bind (hm _).aemeasurable (hm ν).aemeasurable
      _ = ν.bind (Measure.convPow (law ν (n + 1))) := by
          simp_rw [bind_convPow]; rfl

/-! ### The number of tips -/

/-- `sumPow q k` is the law of the sum of `k` independent variables with law `q`. -/
private noncomputable def sumPow (q : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | k + 1 => q.bind fun i => (sumPow q k).map (i + ·)

private lemma map_length_concatPow (g : PMF (List ℕ)) (d k : ℕ) :
    (concatPow g d k).map List.length = sumPow (g.map List.length) k := by
  induction k with
  | zero => rw [concatPow_zero, PMF.pure_map]; rfl
  | succ k ih =>
    rw [concatPow_succ, PMF.map_bind, sumPow, PMF.bind_map, ← ih]
    congr 1
    funext a
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext b
    simp

private lemma map_add_apply (R : PMF ℕ) (i n : ℕ) :
    (R.map (i + ·)) n = if i ≤ n then R (n - i) else 0 := by
  rw [PMF.map_apply]
  split_ifs with h
  · rw [tsum_eq_single (n - i), ite_eq_left (by omega)]
    exact fun b hb => ite_eq_right (by omega)
  · exact tsum_eq_zero_iff.2 fun b => ite_eq_right (by omega)

private lemma toMeasure_bind_map_add (q R : PMF ℕ) :
    (q.bind fun i => R.map (i + ·)).toMeasure = R.toMeasure ∗ q.toMeasure := by
  rw [Measure.ext_iff_singleton]
  intro n
  have hind : Measurable (({n} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞)) := measurable_from_nat
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    ← lintegral_indicator_one (measurableSet_singleton n), Measure.lintegral_conv hind,
    PMF.bind_apply, lintegral_countable']
  have hs : ∀ (p : PMF ℕ) (a : ℕ), p.toMeasure {a} = p a :=
    fun p a => p.toMeasure_apply_singleton a (measurableSet_singleton a)
  simp_rw [lintegral_countable', hs, map_add_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun i => ?_
  rw [← map_add_apply, PMF.map_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases h : n = i + x
  · rw [ite_eq_left h, Set.indicator_of_mem (by simp [h, add_comm])]; simp
  · rw [ite_eq_right h, Set.indicator_of_notMem (by simp; omega)]; simp

private lemma toMeasure_sumPow (q : PMF ℕ) (k : ℕ) :
    (sumPow q k).toMeasure = Measure.convPow q.toMeasure k := by
  induction k with
  | zero => exact PMF.toMeasure_pure 0
  | succ k ih => rw [sumPow, toMeasure_bind_map_add, ih, Measure.convPow_succ]

private lemma toMeasure_bind (p : PMF ℕ) (f : ℕ → PMF ℕ) :
    (p.bind f).toMeasure = p.toMeasure.bind fun k => (f k).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.bind_apply hs measurable_from_nat.aemeasurable,
    lintegral_countable']
  have hs' : ∀ (p : PMF ℕ) (a : ℕ), p.toMeasure {a} = p a :=
    fun p a => p.toMeasure_apply_singleton a (measurableSet_singleton a)
  simp_rw [hs', mul_comm]

/-- **The tips are the generation.** When every tip is kept, the genealogy of depth `T` has one
entry per individual of generation `T`, and the number of entries has the generation-size law
`law ν T` of the Galton–Watson process with offspring law `ν`. -/
theorem toMeasure_map_length_genealogy (T : ℕ) :
    ((genealogy ν (PMF.pure true) T).map List.length).toMeasure = law ν.toMeasure T := by
  induction T with
  | zero =>
    rw [genealogy_zero, PMF.pure_map, PMF.pure_map, PMF.toMeasure_pure]
    rfl
  | succ T ih =>
    rw [genealogy_succ, PMF.map_bind, toMeasure_bind, law_succ_eq_bind_convPow, ← ih]
    simp_rw [map_length_concatPow, toMeasure_sumPow]

end MathlibExt.Probability.GaltonWatson
