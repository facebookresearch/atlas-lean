/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.InducedSpectralGap
import Mathlib.Tactic

/-! # Watching a center and one leaf of the three-state star -/

noncomputable section

namespace MathlibExtTest.InducedSpectralGap

open Finset Matrix ProbabilityTheory
open MathlibExt.Probability.DirichletForm MathlibExt.Probability.FiniteMarkovChain.Induced

private def star : StochasticMatrix 2 where
  prob i j := if i = 0 then (if j = 0 then 0 else 1 / 2) else (if j = 0 then 1 else 0)
  nonneg := by intros; split_ifs <;> norm_num
  row_sum := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ]
private def π (i : Fin 3) : ℝ := if i = 0 then 1 / 2 else 1 / 4
private lemma positive (i : Fin 3) : 0 ≤ π i := by simp only [π]; split_ifs <;> norm_num
private lemma prob : ∑ i, π i = 1 := by norm_num [Fin.sum_univ_succ, π]
private lemma balance : IsDetailedBalance π star.toMatrix := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [StochasticMatrix.toMatrix, star, π]
private def kept : Finset (Fin 3) := {0, 1}
private def c : kept := ⟨0, by decide⟩
private def l : kept := ⟨1, by decide⟩
private lemma two (f : kept → ℝ) : ∑ i, f i = f c + f l := by
  rw [show (univ : Finset kept) = {c, l} by decide, sum_insert (by decide), sum_singleton]
private lemma reach : ∀ x ∉ kept, ∃ n : ℕ, ∃ a ∈ kept, 0 < (star.toMatrix ^ n) x a := by
  intro x hx; have e : x = 2 := by revert hx; fin_cases x <;> decide
  subst x; exact ⟨1, 0, by decide, by rw [pow_one]; norm_num [StochasticMatrix.toMatrix, star]⟩
private def lift (f : kept → ℝ) (i : Fin 3) := if i = 1 then f l else f c
private lemma boundary (f : kept → ℝ) (a : kept) : lift f a = f a := by
  have pair : a = c ∨ a = l := (by decide : ∀ a : kept, a = c ∨ a = l) a
  rcases pair with rfl | rfl <;> norm_num [lift, c, l]
private lemma ext (f : kept → ℝ) : extension star kept f = lift f := by
  symm; apply ((harmonic_extension star kept reach f).1 _).mp; refine ⟨boundary f, ?_⟩
  intro x hx; have e : x = 2 := by revert hx; fin_cases x <;> decide
  subst x; norm_num [lift, star, StochasticMatrix.toMatrix, mulVec, dotProduct, Fin.sum_univ_succ]

-- The deleted leaf can produce an immediate *observed* self-loop at the center, even
-- though the original walk never holds and a one-step move from the center inside the
-- observed set would have to go to the retained leaf.
private lemma action (f : kept → ℝ) : (traceKernel star kept *ᵥ f) c = (f c + f l) / 2 ∧
    (traceKernel star kept *ᵥ f) l = f c := by
  have h := (harmonic_extension star kept reach f).2
  rw [← h, ← h, ext]; constructor <;>
    norm_num [lift, star, StochasticMatrix.toMatrix, mulVec, dotProduct,
      Fin.sum_univ_succ, c, l]; ring
example : traceKernel star kept c c = 1 / 2 ∧ traceKernel star kept c l = 1 / 2 ∧
    traceKernel star kept l c = 1 ∧ traceKernel star kept l l = 0 := by
  have cross : c ≠ l := by decide
  have a := action (Pi.single c 1); have b := action (Pi.single l 1)
  simp [Matrix.col, Pi.single_eq_of_ne cross, Pi.single_eq_of_ne (Ne.symm cross)] at a b
  exact ⟨by simpa only [one_div] using a.1, by simpa only [one_div] using b.1, a.2, b.2⟩

private abbrev q := conditioned π kept
private lemma mass : 0 < ∑ a : kept, π a := by rw [two]; norm_num [π, c, l]
private lemma qc : q c = 2 / 3 := by unfold q conditioned; rw [two]; norm_num [π, c, l]
private lemma ql : q l = 1 / 3 := by unfold q conditioned; rw [two]; norm_num [π, c, l]
private lemma qprob : (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1 := conditioned_probability kept positive mass
private lemma traceBalance : IsDetailedBalance q (traceKernel star kept) := by
  intro a b; have h := trace_reversible star kept reach balance a b
  change (π a / _) * _ = (π b / _) * _; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h]
private lemma traceE (f : kept → ℝ) :
    form q (traceKernel star kept - 1) f f = (f c - f l) ^ 2 / 3 := by
  rw [form_sub_one_self_eq_sum_mul_sub_mulVec (fun a ↦ (trace_return star kept reach a).2.2)
    traceBalance, two, qc, ql, (action f).1, (action f).2]; ring
private lemma traceV (f : kept → ℝ) : weightedVariance q f = 2 * (f c - f l) ^ 2 / 9 := by
  rw [weightedVariance_eq_sum_sq_sub qprob.2, two, two, qc, ql]; ring
private lemma traceGap : spectralGap q qprob.1 qprob.2 (traceKernel star kept) = 3 / 2 := by
  let f : kept → ℝ := Pi.single c 1
  have v : weightedVariance q f = 2 / 9 := by
    rw [traceV]; norm_num [f, Pi.single_eq_of_ne (by decide : l ≠ c)]
  have e : form q (traceKernel star kept - 1) f f = 1 / 3 := by
    rw [traceE]; norm_num [f, Pi.single_eq_of_ne (by decide : l ≠ c)]
  apply le_antisymm
  · have h := spectralGap_mul_weightedVariance_le qprob.1 qprob.2
      (fun i j ↦ (trace_return star kept reach i).2.1 j)
      (fun i ↦ (trace_return star kept reach i).2.2) f
    rw [v, e] at h; linarith
  · apply le_spectralGap _ _ ⟨f, by rw [v]; norm_num⟩; intro g; rw [traceE, traceV]; linarith
private lemma star_split (f : Fin 3 → ℝ) :
    form π (star.toMatrix - 1) f f = weightedVariance π f + (2 * f 0 - f 1 - f 2) ^ 2 / 16 := by
  rw [weightedVariance_eq_sum_sq_sub prob,
    form_sub_one_self_eq_sum_mul_sub_mulVec (P := star.toMatrix) star.row_sum balance]
  simp [Fin.sum_univ_succ, mulVec, dotProduct, StochasticMatrix.toMatrix, star, π]; ring
private lemma fullGap : spectralGap π positive prob star.toMatrix = 1 := by
  let f : Fin 3 → ℝ := ![0, 1, -1]
  have v : weightedVariance π f = 1 / 2 := by
    rw [weightedVariance_eq_sum_sq_sub prob]; norm_num [π, f, Fin.sum_univ_succ]
  have e : form π (star.toMatrix - 1) f f = 1 / 2 := by rw [star_split, v]; norm_num [f]
  apply le_antisymm
  · have h := spectralGap_mul_weightedVariance_le (P := star.toMatrix)
      positive prob star.nonneg star.row_sum f
    rw [v, e] at h; linarith
  · apply le_spectralGap _ _ ⟨f, by rw [v]; norm_num⟩
    intro g; rw [star_split]; nlinarith [sq_nonneg (2 * g 0 - g 1 - g 2)]

-- The ordinary gap strictly increases, from 1 to 3/2. The underlying star has period two.
example : spectralGap π positive prob star.toMatrix <
    spectralGap q qprob.1 qprob.2 (traceKernel star kept) := by
  rw [fullGap, traceGap]; norm_num

-- With boundary values zero at the center and one at the observed leaf, the optimal
-- value at the deleted leaf is zero. Changing it to one doubles the unnormalized energy.
example : let f : kept → ℝ := Pi.single l 1
    let g : Fin 3 → ℝ := ![0, 1, 1]
    form π (star.toMatrix - 1) (extension star kept f) (extension star kept f) = 1 / 4 ∧
      form π (star.toMatrix - 1) g g = 1 / 2 := by
  intro f g; rw [ext]; constructor <;> rw [star_split, weightedVariance_eq_sum_sq_sub prob]
  · norm_num [f, lift, π, Fin.sum_univ_succ, Pi.single_eq_of_ne (by decide : c ≠ l)]
  · norm_num [g, π, Fin.sum_univ_succ]

-- The library uses zero for an empty Rayleigh infimum. A singleton's Poincaré
-- inequality holds but its numerical gap is zero, below the original gap of one.
example : let A : Finset (Fin 3) := {0}
    let massPos : 0 < ∑ a : A, π a := sum_pos' (fun i _ ↦ positive i.val)
      ⟨⟨0, by decide⟩, mem_univ _, by norm_num [π]⟩
    let hq := conditioned_probability A positive massPos
    spectralGap (conditioned π A) hq.1 hq.2 (traceKernel star A) = 0 := by
  intro A _ hq
  have same (i j : A) : i = j := by
    apply Subtype.ext
    exact (mem_singleton.mp i.property).trans (mem_singleton.mp j.property).symm
  have z (f : A → ℝ) : weightedVariance (conditioned π A) f = 0 := by
    unfold weightedVariance; have diff (i j : A) : f i - f j = 0 := by rw [same i j, sub_self]
    simp [diff]
  simp [spectralGap, z]

-- Forward harmonic extension need not minimize the energy without detailed balance.
-- On the directed three-cycle the omitted state goes to state zero with probability one.
private def directed : StochasticMatrix 2 where
  prob i j := if j = i + 1 then 1 else 0
  nonneg := by intros; split <;> norm_num
  row_sum := by intro i; simp

example :
    let m := fun _ : Fin 3 ↦ (1 / 3 : ℝ)
    let f : kept → ℝ := Pi.single l 1
    let v : Fin 3 → ℝ := ![0, 1, 1 / 2]
    ¬ IsDetailedBalance m directed.toMatrix ∧ (∀ a : kept, v a = f a) ∧
      form m (directed.toMatrix - 1) (extension directed kept f) (extension directed kept f) =
        1 / 3 ∧ form m (directed.toMatrix - 1) v v = 1 / 4 := by
  intro m f v
  have access : ∀ x ∉ kept, ∃ n : ℕ, ∃ a ∈ kept, 0 < (directed.toMatrix ^ n) x a := by
    intro x hx; have eq : x = 2 := by revert hx; fin_cases x <;> decide
    subst x; refine ⟨1, 0, by decide, ?_⟩
    rw [pow_one]; norm_num [StochasticMatrix.toMatrix, directed]
  have E : extension directed kept f = lift f := by
    symm; apply ((harmonic_extension directed kept access f).1 _).mp; refine ⟨boundary f, ?_⟩
    intro x hx; have eq : x = 2 := by revert hx; fin_cases x <;> decide
    subst x; norm_num [lift, directed, StochasticMatrix.toMatrix, mulVec, dotProduct,
      Fin.sum_univ_succ]
  refine ⟨fun bal ↦ ?_, ?_, ?_, ?_⟩
  · have h := bal 0 1; norm_num [m, StochasticMatrix.toMatrix, directed] at h
  · intro a; have pair : a = c ∨ a = l := (by decide : ∀ a : kept, a = c ∨ a = l) a
    rcases pair with rfl | rfl <;> norm_num [v, f, c, l]
  · rw [E, form_sub_one (P := directed.toMatrix) m directed.row_sum]
    norm_num [m, StochasticMatrix.toMatrix, directed, lift, f, Fin.sum_univ_succ,
      Pi.single_eq_of_ne (by decide : c ≠ l)]
  · rw [form_sub_one (P := directed.toMatrix) m directed.row_sum]
    norm_num [m, StochasticMatrix.toMatrix, directed, v,
      Fin.sum_univ_succ]

end MathlibExtTest.InducedSpectralGap
