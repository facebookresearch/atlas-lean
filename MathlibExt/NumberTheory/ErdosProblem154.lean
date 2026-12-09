/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/154.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c): the statements of `erdos_154` and
`erdos_154.variants.lindstrom`, combined as the definition of `conjecture`.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import MathlibExt.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Erdős Problem 154

This module defines `conjecture` and proves `conjecture_holds`: for Sidon sequences contained
in `{0, …, N k}`, with `N k` tending to infinity and cardinality divided by `Real.sqrt (N k)`
tending to one, both the sets and their distinct sumsets equidistribute modulo every fixed
`m ≥ 2`. A bound on additive energy controls the residue second moments; ordered-pair counting
then gives the sumset limit, with a negligible diagonal contribution.

Source: M. N. Kolountzakis,
On the uniform distribution in residue classes of dense sets of integers with distinct sums,
arXiv:math/9808061 (J. Number Theory 76 (1999)), https://arxiv.org/abs/math/9808061; Erdos
Problems #154, https://www.erdosproblems.com/154; formal-conjectures ErdosProblems/154.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/154.lean.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace MathlibExt.NumberTheory.ErdosProblem154Wanted

open Classical in
/-- **Equidistribution of dense Sidon sets and their sumsets modulo m.** The statement that the
following holds for every natural number $m \ge 2$, every sequence $(N_k)$ of natural numbers with
$N_k \to \infty$ and every sequence of finite Sidon sets $A_k \subseteq \{0, \dots, N_k\}$ with
$|A_k| / \sqrt{N_k} \to 1$, and for every residue $i < m$: the proportion of the elements of the
sumset $A_k + A_k = \{a + b : a, b \in A_k\}$ that are congruent to $i$ modulo $m$ tends to $1/m$,
and the number of elements of $A_k$ congruent to $i$ modulo $m$, divided by $\sqrt{N_k}$, tends to
$1/m$.

Reading "all small moduli" as each fixed modulus $m \ge 2$, this statement strengthens Erdős Problem
154 as posed, which erdosproblems.com/154 states as: "Let $A\subset \{1,\ldots,N\}$ be a Sidon set
with $\lvert A\rvert\sim N^{1/2}$. Must $A+A$ be well-distributed over all small moduli? In
particular, must about half the elements of $A+A$ be even and half odd?" Here the sets lie in
$\{0, \dots, N_k\}$ rather than $\{1, \dots, N\}$, and the statement also asks for the
equidistribution of the sets $A_k$ themselves, of which the site says: "Lindström [Li98] has shown
this is true for $A$ itself, subsequently strengthened by Kolountzakis [Ko99]."

Source: T. F. Bloom, Erdős Problems, Problem #154, https://www.erdosproblems.com/154 (status record:
teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines
2845–2849, informal status "proved", last update 2026-02-06); B. Lindström, Well distribution of
Sidon sets in residue classes, J. Number Theory 69 (1998), 197–200,
https://doi.org/10.1006/jnth.1997.2217; M. N. Kolountzakis, On the uniform distribution in residue
classes of dense sets of integers with distinct sums, J. Number Theory 76 (1999), 147–153,
https://doi.org/10.1006/jnth.1998.2351. -/
def conjecture : Prop :=
  (∀ (m : ℕ) (_hm : 2 ≤ m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ),
    Tendsto (fun k => (N k : ℝ)) atTop atTop →
    (∀ k, ∀ x ∈ A k, x ≤ N k) →
    (∀ k, (A k : Set ℕ).IsSidon) →
    Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1) →
    ∀ i < m, Tendsto
      (fun k => (((A k + A k).filter (fun s => s % m = i)).card : ℝ) / ((A k + A k).card : ℝ))
      atTop (nhds (1 / m))) ∧
  (∀ (m : ℕ) (_hm : 2 ≤ m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ),
    Tendsto (fun k => (N k : ℝ)) atTop atTop →
    (∀ k, ∀ x ∈ A k, x ≤ N k) →
    (∀ k, (A k : Set ℕ).IsSidon) →
    Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1) →
    ∀ i < m, Tendsto
      (fun k => (((A k).filter (fun a => a % m = i)).card : ℝ) / Real.sqrt (N k))
      atTop (nhds (1 / m)))

private theorem translated_overlap_le_one (A : Finset ℕ)
    (hA : (A : Set ℕ).IsSidon) (u v : ℕ) (huv : u ≠ v) :
    ((A ×ˢ A).filter (fun p => p.1 + u = p.2 + v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  obtain ⟨hab, he₁⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  obtain ⟨hcd, he₂⟩ := Finset.mem_filter.mp hcd
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
  rcases hA a ha d hd c hc b hb (by omega) with h | h
  · exact Prod.ext h.1 h.2.symm
  · have : u = v := by omega
    exact (huv this).elim

private theorem fiber_cauchy (A T U : Finset ℕ) (i m : ℕ)
    (hT : ∀ t ∈ T, t % m = 0)
    (hU : ∀ a ∈ A, ∀ t ∈ T, a + t ∈ U) :
    ((A.filter (fun a => a % m = i)).card * T.card) ^ 2 ≤
      (U.filter (fun s => s % m = i)).card *
        (A.filter (fun a => a % m = i)).addEnergy T := by
  have hmem : ∀ p ∈ (A.filter (fun a => a % m = i)) ×ˢ T,
      p.1 + p.2 ∈ U.filter (fun s => s % m = i) := by
    intro p hp
    obtain ⟨ha, ht⟩ := Finset.mem_product.mp hp
    obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hU p.1 ha p.2 ht, by simp [Nat.add_mod, hT p.2 ht, ← hi]⟩
  have h := Finset.card_sq_le_card_mul_addEnergy
    (A.filter (fun a => a % m = i)) T (U.filter (fun s => s % m = i))
  simpa only [Finset.filter_eq_self.mpr hmem, Finset.card_product] using h

private theorem energy_bound_via_overlaps (A T : Finset ℕ)
    (hA : (A : Set ℕ).IsSidon) :
    A.addEnergy T ≤ A.card * T.card + T.card * (T.card - 1) := by
  let Q := ((A ×ˢ A) ×ˢ T ×ˢ T).filter (fun p => p.1.1 + p.2.1 = p.1.2 + p.2.2)
  have hmaps : Set.MapsTo (fun p : (ℕ × ℕ) × ℕ × ℕ => p.2) (Q : Set _) (↑(T ×ˢ T) : Set _) := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have hfiber : ∀ t ∈ T ×ˢ T,
      (Q.filter (fun p => p.2 = t)).card =
        ((A ×ˢ A).filter (fun p => p.1 + t.1 = p.2 + t.2)).card := by
    intro t ht
    symm
    apply Finset.card_bij (fun p _ => (p, t))
    · intro p hp
      simp only [Q, Finset.mem_filter] at hp ⊢
      exact ⟨⟨Finset.mem_product.mpr ⟨hp.1, ht⟩, hp.2⟩, trivial⟩
    · intro p _ q _ h
      exact congrArg Prod.fst h
    · intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
      exact ⟨p.1, Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp hp).1, by simpa only [← he] using heq⟩,
        Prod.ext rfl he.symm⟩
  have hsplit : A.addEnergy T = ∑ u ∈ T, ∑ v ∈ T,
      ((A ×ˢ A).filter (fun p => p.1 + u = p.2 + v)).card := by
    calc
      _ = ∑ t ∈ T ×ˢ T, (Q.filter (fun p => p.2 = t)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ t ∈ T ×ˢ T,
          ((A ×ˢ A).filter (fun p => p.1 + t.1 = p.2 + t.2)).card :=
        Finset.sum_congr rfl hfiber
      _ = _ := Finset.sum_product _ _ _
  rw [hsplit]
  calc
    _ ≤ ∑ u ∈ T, ∑ v ∈ T, if u = v then A.card else 1 := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      by_cases huv : u = v
      · subst v
        simp only [↓reduceIte, Nat.add_right_cancel_iff]
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro p hp
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p hp q hq he
          have hp' := (Finset.mem_filter.mp hp).2
          have hq' := (Finset.mem_filter.mp hq).2
          exact Prod.ext he (hp'.symm.trans (he.trans hq'))
      · simpa only [huv, ↓reduceIte] using translated_overlap_le_one A hA u v huv
    _ = A.card * T.card + T.card * (T.card - 1) := by
      have hsum : ∀ u ∈ T, (∑ v ∈ T, if u = v then A.card else 1) =
          A.card + (T.card - 1) := by
        intro u hu
        rw [← Finset.sum_erase_add _ _ hu]
        simp only [↓reduceIte]
        rw [Finset.sum_congr rfl (fun v hv => ite_eq_right
          (fun h => (Finset.mem_erase.mp hv).1 h.symm))]
        simp [Finset.card_erase_of_mem hu, Nat.add_comm]
      simp_rw [Finset.sum_congr rfl hsum]
      simp [Nat.mul_add, Nat.mul_comm]

private theorem residue_moment_bound (A T U : Finset ℕ) (m B : ℕ)
    (hm : 0 < m) (hA : (A : Set ℕ).IsSidon)
    (hT : ∀ t ∈ T, t % m = 0)
    (hU : ∀ a ∈ A, ∀ t ∈ T, a + t ∈ U)
    (hB : ∀ i < m, (U.filter (fun s => s % m = i)).card ≤ B) :
    T.card ^ 2 * (∑ i ∈ Finset.range m, (A.filter (fun a => a % m = i)).card ^ 2) ≤
      B * (A.card * T.card + T.card * (T.card - 1)) := by
  let Q := ((A ×ˢ A) ×ˢ T ×ˢ T).filter (fun p => p.1.1 + p.2.1 = p.1.2 + p.2.2)
  have hmaps : Set.MapsTo (fun p : (ℕ × ℕ) × ℕ × ℕ => p.1.1 % m)
      (Q : Set _) (↑(Finset.range m) : Set _) := by
    intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hfiber : ∀ i, (Q.filter (fun p => p.1.1 % m = i)).card =
      (A.filter (fun a => a % m = i)).addEnergy T := by
    intro i
    unfold Finset.addEnergy
    congr 1
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨⟨ha, hb⟩, hu, hv⟩, he⟩, hi⟩
      have hmod : p.1.1 % m = p.1.2 % m := by
        have h := congrArg (fun n => n % m) he
        simpa only [Nat.add_mod, hT p.2.1 hu, hT p.2.2 hv,
          Nat.add_zero, Nat.mod_mod] using h
      exact ⟨⟨⟨⟨ha, hi⟩, hb, hmod.symm.trans hi⟩, hu, hv⟩, he⟩
    · rintro ⟨⟨⟨⟨ha, hi⟩, hb, _⟩, hu, hv⟩, he⟩
      exact ⟨⟨⟨⟨ha, hb⟩, hu, hv⟩, he⟩, hi⟩
  have hsplit : A.addEnergy T = ∑ i ∈ Finset.range m,
      (A.filter (fun a => a % m = i)).addEnergy T := by
    calc
      _ = ∑ i ∈ Finset.range m, (Q.filter (fun p => p.1.1 % m = i)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ = _ := Finset.sum_congr rfl (fun i _ => hfiber i)
  calc
    _ = ∑ i ∈ Finset.range m,
        ((A.filter (fun a => a % m = i)).card * T.card) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.mul_pow, Nat.mul_comm]
    _ ≤ ∑ i ∈ Finset.range m,
        B * (A.filter (fun a => a % m = i)).addEnergy T := by
      apply Finset.sum_le_sum
      intro i hi
      exact (fiber_cauchy A T U i m hT hU).trans
        (Nat.mul_le_mul_right _ (hB i (Finset.mem_range.mp hi)))
    _ = B * A.addEnergy T := by rw [← Finset.mul_sum, ← hsplit]
    _ ≤ _ := Nat.mul_le_mul_left _ (energy_bound_via_overlaps A T hA)

private theorem interval_residue_card_le (N m L i : ℕ) (hm : 0 < m) (hi : i < m) :
    ((Finset.range (N + m * L)).filter (fun s => s % m = i)).card ≤ N / m + L + 1 := by
  have h := Nat.count_modEq_card (N + m * L) hm i
  rw [Nat.count_eq_card_filter_range] at h
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hi] at h
  rw [h, Nat.add_mul_div_left N L hm]
  split <;> omega

private theorem residue_interval_bound (A : Finset ℕ) (N m L : ℕ)
    (hm : 0 < m) (hA : (A : Set ℕ).IsSidon)
    (hN : ∀ a ∈ A, a ≤ N) :
    L ^ 2 * (∑ i ∈ Finset.range m, (A.filter (fun a => a % m = i)).card ^ 2) ≤
      (N / m + L + 1) * (A.card * L + L * (L - 1)) := by
  let T := (Finset.range L).image (fun t => m * t)
  have hcard : T.card = L := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range L
    · exact fun a b h => Nat.eq_of_mul_eq_mul_left hm h
  have hT : ∀ t ∈ T, t % m = 0 := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact Nat.mul_mod_right m u
  have hU : ∀ a ∈ A, ∀ t ∈ T, a + t ∈ Finset.range (N + m * L) := by
    intro a ha t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr
      (Nat.add_lt_add_of_le_of_lt (hN a ha) (Nat.mul_lt_mul_of_pos_left
        (Finset.mem_range.mp hu) hm))
  have h := residue_moment_bound A T (Finset.range (N + m * L)) m
    (N / m + L + 1) hm hA hT hU (fun i hi => interval_residue_card_le N m L i hm hi)
  simpa only [hcard] using h

private theorem residue_deviation_bound (A : Finset ℕ) (N m L i : ℕ)
    (hm : 0 < m) (hL : 0 < L) (hN : 0 < N) (hi : i < m)
    (hA : (A : Set ℕ).IsSidon) (hAN : ∀ a ∈ A, a ≤ N) :
    (((A.filter (fun a => a % m = i)).card : ℝ) / Real.sqrt N - 1 / m) ^ 2 ≤
      ((N / m + L + 1 : ℕ) : ℝ) / N * ((A.card : ℝ) / L + 1) -
        2 * ((A.card : ℝ) / Real.sqrt N) / m + 1 / m := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : (∑ j ∈ Finset.range m, ((A.filter (fun a => a % m = j)).card : ℝ)) =
      (A.card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro a _
    exact Finset.mem_range.mpr (Nat.mod_lt a hm)
  have hfinite := residue_interval_bound A N m L hm hA hAN
  have hfiniteR : (L : ℝ) ^ 2 *
      (∑ j ∈ Finset.range m, ((A.filter (fun a => a % m = j)).card : ℝ) ^ 2) ≤
        ((N / m + L + 1 : ℕ) : ℝ) * ((A.card : ℝ) * L + L * (L - 1 : ℕ)) := by
    exact_mod_cast hfinite
  have hsum : (∑ j ∈ Finset.range m,
      ((A.filter (fun a => a % m = j)).card : ℝ) ^ 2) ≤
        ((N / m + L + 1 : ℕ) : ℝ) * ((A.card : ℝ) / L + 1) := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hLR)).mp
    have hsub : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    have hU : (0 : ℝ) ≤ ((N / m + L + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have heq : (L : ℝ) ^ 2 * (((N / m + L + 1 : ℕ) : ℝ) * ((A.card : ℝ) / L + 1)) =
        ((N / m + L + 1 : ℕ) : ℝ) * ((A.card : ℝ) * L + L ^ 2) := by
      field_simp
    rw [heq]
    nlinarith [mul_nonneg hU (mul_nonneg hLR.le (sub_nonneg.mpr hsub))]
  have hidentity : (∑ j ∈ Finset.range m,
      (((A.filter (fun a => a % m = j)).card : ℝ) / Real.sqrt N - 1 / m) ^ 2) =
      (∑ j ∈ Finset.range m, ((A.filter (fun a => a % m = j)).card : ℝ) ^ 2) / N -
        2 * ((A.card : ℝ) / Real.sqrt N) / m + 1 / m := by
    simp_rw [sub_sq, div_pow, Real.sq_sqrt hNR.le]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_mul, ← Finset.mul_sum, hc, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hNR).ne']
  calc
    _ ≤ ∑ j ∈ Finset.range m,
        (((A.filter (fun a => a % m = j)).card : ℝ) / Real.sqrt N - 1 / m) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hi)
    _ = _ := hidentity
    _ ≤ _ := by
      have hdiv := (div_le_div_iff_of_pos_right hNR).mpr hsum
      rw [mul_div_right_comm] at hdiv
      linarith

private theorem lindstrom_limit (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hAN : ∀ k, ∀ a ∈ A k, a ≤ N k)
    (hA : ∀ k, (A k : Set ℕ).IsSidon)
    (hdense : Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1))
    (i : ℕ) (hi : i < m) :
    Tendsto (fun k => (((A k).filter (fun a => a % m = i)).card : ℝ) / Real.sqrt (N k))
      atTop (nhds (1 / m)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε ^ 2 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let L : ℕ → ℕ := fun k => ⌊δ * (N k : ℝ)⌋₊ + 1
  have hNpos : ∀ᶠ k in atTop, (0 : ℝ) < N k := hN.eventually_gt_atTop 0
  have hrecip : Tendsto (fun k => (1 : ℝ) / N k) atTop (nhds 0) :=
    hN.const_div_atTop 1
  have hLratio : Tendsto (fun k => (L k : ℝ) / N k) atTop (nhds δ) := by
    have hfloor := (tendsto_nat_floor_mul_div_atTop hδ.le).comp hN
    simpa only [Function.comp_def, L, Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      hfloor.add hrecip
  have hNmratio : Tendsto (fun k => ((N k / m : ℕ) : ℝ) / N k) atTop (nhds (1 / m)) := by
    have hfloor := (tendsto_nat_floor_mul_div_atTop
      (show (0 : ℝ) ≤ 1 / m by positivity)).comp hN
    simpa only [Function.comp_def, one_div_mul_eq_div, Nat.floor_div_natCast,
      Nat.floor_natCast] using hfloor
  have hsqrt : Tendsto (fun k => Real.sqrt (N k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hKN : Tendsto (fun k => ((A k).card : ℝ) / N k) atTop (nhds 0) := by
    have h := hdense.mul (hsqrt.const_div_atTop 1)
    simpa only [Function.comp_def, div_mul_div_comm, mul_one, ← sq,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_zero] using h
  have hKL : Tendsto (fun k => ((A k).card : ℝ) / L k) atTop (nhds 0) := by
    have h := hKN.div hLratio hδ.ne'
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [hNpos] with k hk
    exact div_div_div_cancel_right₀ hk.ne' _ _
  have hUratio : Tendsto (fun k => ((N k / m + L k + 1 : ℕ) : ℝ) / N k)
      atTop (nhds (1 / m + δ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      (hNmratio.add hLratio).add hrecip
  have hbound : Tendsto
      (fun k => ((N k / m + L k + 1 : ℕ) : ℝ) / N k * (((A k).card : ℝ) / L k + 1) -
        2 * (((A k).card : ℝ) / Real.sqrt (N k)) / m + 1 / m)
      atTop (nhds δ) := by
    have h := (hUratio.mul (hKL.add_const 1)).sub
      ((hdense.const_mul 2).div_const (m : ℝ))
    have h := h.add_const (1 / (m : ℝ))
    convert h using 1
    congr 1
    ring
  have hδlt : δ < ε ^ 2 := by dsimp [δ]; nlinarith [sq_pos_of_pos hε]
  have hevent := hbound.eventually_lt_const hδlt
  filter_upwards [hevent, hNpos] with k hk hNk
  rw [Real.dist_eq]
  have hfinite := residue_deviation_bound (A k) (N k) m (L k) i hm
    (by dsimp [L]; omega) (Nat.cast_pos.mp hNk) hi (hA k) (hAN k)
  have hsquare := hfinite.trans_lt hk
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by simpa only [sq_abs] using hsquare)

private theorem sidon_filtered_sumset_count (A : Finset ℕ)
    (hA : (A : Set ℕ).IsSidon) (P : ℕ → Prop) [DecidablePred P] :
    2 * ((A + A).filter P).card =
      ((A ×ˢ A).filter (fun p => P (p.1 + p.2))).card +
        (A.filter (fun a => P (a + a))).card := by
  let R := (A ×ˢ A).filter (fun p => P (p.1 + p.2))
  let D := R.filter (fun p => p.1 ≤ p.2)
  let F := R.filter (fun p => p.1 < p.2)
  let G := R.filter (fun p => p.2 < p.1)
  let E := R.filter (fun p => p.1 = p.2)
  have hD : D.card = ((A + A).filter P).card := by
    apply Finset.card_bij (fun p _ => p.1 + p.2)
    · intro p hp
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, hP⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨p.1, ha, p.2, hb, rfl⟩, hP⟩
    · intro p hp q hq he
      obtain ⟨hp, hpord⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq, hqord⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hq, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      obtain ⟨hc, hd⟩ := Finset.mem_product.mp hq
      rcases hA p.1 ha p.2 hb q.1 hc q.2 hd he with h | h
      · exact Prod.ext h.1 h.2
      · apply Prod.ext <;> omega
    · intro s hs
      obtain ⟨hs, hP⟩ := Finset.mem_filter.mp hs
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
      by_cases hab : a ≤ b
      · exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hP⟩, hab⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩,
            by simpa only [Nat.add_comm] using hP⟩, by omega⟩, Nat.add_comm b a⟩
  have hFG : F.card = G.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [F, G, R, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by simpa only [Nat.add_comm] using hp.1.2⟩, hp.2⟩
    · intro p _ q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [F, G, R, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by simpa only [Nat.add_comm] using hp.1.2⟩, hp.2⟩
  have hE : E.card = (A.filter (fun a => P (a + a))).card := by
    symm
    apply Finset.card_bij (fun a _ => (a, a))
    · intro a ha
      simp only [E, R, Finset.mem_filter, Finset.mem_product] at ha ⊢
      exact ⟨⟨⟨ha.1, ha.1⟩, ha.2⟩, trivial⟩
    · intro a _ b _ h
      exact congrArg Prod.fst h
    · intro p hp
      simp only [E, R, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨p.1, Finset.mem_filter.mpr
        ⟨hp.1.1.1, by simpa only [← hp.2] using hp.1.2⟩, Prod.ext rfl hp.2⟩
  have hRDG : R.card = D.card + G.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := R) (fun p => p.1 ≤ p.2)]
    simp only [D, G, not_le]
  have hDFE : D.card = F.card + E.card := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (fun p => p.1 < p.2)
    have hF : D.filter (fun p => p.1 < p.2) = F := by
      ext p
      simp only [D, F, Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, Nat.le_of_lt h.2⟩, h.2⟩
    have hE' : D.filter (fun p => ¬ p.1 < p.2) = E := by
      ext p
      simp only [D, E, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨h.1.1, by omega⟩
      · intro h
        exact ⟨⟨h.1, h.2.le⟩, by omega⟩
    rw [hF, hE'] at h
    exact h.symm
  dsimp [R] at hRDG
  omega

private theorem mod_add_complement (m i j a b : ℕ) (hm : 0 < m)
    (hi : i < m) (hj : j < m) (ha : a % m = j) :
    (a + b) % m = i ↔ b % m = (i + m - j) % m := by
  let r := (i + m - j) % m
  have hr : r < m := Nat.mod_lt _ hm
  have hcomp : (j + r) % m = i := by
    calc
      _ = (j + (i + m - j)) % m := by simp only [r, Nat.add_mod, Nat.mod_mod]
      _ = (i + m) % m := congrArg (fun n => n % m) (by omega)
      _ = i := by simp only [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have haj : Nat.ModEq m a j := by
    change a % m = j % m
    simpa only [Nat.mod_eq_of_lt hj] using ha
  constructor
  · intro hab
    have hsum : Nat.ModEq m (a + b) (j + r) := hab.trans hcomp.symm
    have h := haj.add_left_cancel hsum
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using h
  · intro hb
    have hbr : Nat.ModEq m b r := by
      change b % m = r % m
      simpa only [Nat.mod_eq_of_lt hr] using hb
    have h := haj.add hbr
    change (a + b) % m = (j + r) % m at h
    exact h.trans hcomp

private theorem ordered_residue_count (A : Finset ℕ) (m i : ℕ)
    (hm : 0 < m) (hi : i < m) :
    ((A ×ˢ A).filter (fun p => (p.1 + p.2) % m = i)).card =
      ∑ j ∈ Finset.range m, (A.filter (fun a => a % m = j)).card *
        (A.filter (fun a => a % m = (i + m - j) % m)).card := by
  let R := (A ×ˢ A).filter (fun p => (p.1 + p.2) % m = i)
  have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 % m)
      (R : Set _) (↑(Finset.range m) : Set _) := by
    intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have hfiber : ∀ j ∈ Finset.range m, (R.filter (fun p => p.1 % m = j)).card =
      (A.filter (fun a => a % m = j)).card *
        (A.filter (fun a => a % m = (i + m - j) % m)).card := by
    intro j hj
    rw [← Finset.card_product]
    congr 1
    ext p
    simp only [R, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hsum⟩, hjp⟩
      exact ⟨⟨ha, hjp⟩, hb,
        (mod_add_complement m i j p.1 p.2 hm hi (Finset.mem_range.mp hj) hjp).mp hsum⟩
    · rintro ⟨⟨ha, hjp⟩, hb, hbr⟩
      exact ⟨⟨⟨ha, hb⟩,
        (mod_add_complement m i j p.1 p.2 hm hi (Finset.mem_range.mp hj) hjp).mpr hbr⟩, hjp⟩
  calc
    _ = ∑ j ∈ Finset.range m, (R.filter (fun p => p.1 % m = j)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = _ := Finset.sum_congr rfl hfiber

private theorem sumset_limit (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hN : Tendsto (fun k => (N k : ℝ)) atTop atTop)
    (hAN : ∀ k, ∀ a ∈ A k, a ≤ N k)
    (hA : ∀ k, (A k : Set ℕ).IsSidon)
    (hdense : Tendsto (fun k => ((A k).card : ℝ) / Real.sqrt (N k)) atTop (nhds 1))
    (i : ℕ) (hi : i < m) :
    Tendsto (fun k => (((A k + A k).filter (fun s => s % m = i)).card : ℝ) /
      ((A k + A k).card : ℝ)) atTop (nhds (1 / m)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hKN : Tendsto (fun k => ((A k).card : ℝ) / N k) atTop (nhds 0) := by
    have hsqrt := Real.tendsto_sqrt_atTop.comp hN
    have h := hdense.mul (hsqrt.const_div_atTop 1)
    simpa only [Function.comp_def, div_mul_div_comm, mul_one, ← sq,
      Real.sq_sqrt (Nat.cast_nonneg _), mul_zero] using h
  have hordered : Tendsto
      (fun k => (((A k ×ˢ A k).filter (fun p => (p.1 + p.2) % m = i)).card : ℝ) / N k)
      atTop (nhds (1 / m)) := by
    have hsum := tendsto_finsetSum (Finset.range m) (fun j hj =>
      (lindstrom_limit m hm N A hN hAN hA hdense j (Finset.mem_range.mp hj)).mul
        (lindstrom_limit m hm N A hN hAN hA hdense ((i + m - j) % m)
          (Nat.mod_lt _ hm)))
    convert hsum using 1
    · ext k
      rw [ordered_residue_count (A k) m i hm hi]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    · congr 1
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
  have hdiag : Tendsto
      (fun k => (((A k).filter (fun a => (a + a) % m = i)).card : ℝ) / N k)
      atTop (nhds 0) := by
    apply squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun k => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)) hKN
  have hnum : Tendsto
      (fun k => 2 * (((A k + A k).filter (fun s => s % m = i)).card : ℝ) / N k)
      atTop (nhds (1 / m)) := by
    have h := hordered.add hdiag
    simp only [add_zero] at h
    apply h.congr
    intro k
    rw [← add_div]
    congr 1
    symm
    exact_mod_cast sidon_filtered_sumset_count (A k) (hA k) (fun s => s % m = i)
  have hden : Tendsto (fun k => 2 * ((A k + A k).card : ℝ) / N k) atTop (nhds 1) := by
    have h := (hdense.pow 2).add hKN
    simp only [one_pow, add_zero] at h
    apply h.congr
    intro k
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← add_div]
    congr 1
    have hcount := sidon_filtered_sumset_count (A k) (hA k) (fun _ => True)
    simp only [Finset.filter_true, Finset.card_product] at hcount
    have hcountR : 2 * ((A k + A k).card : ℝ) = ((A k).card : ℝ) ^ 2 + (A k).card := by
      exact_mod_cast (by simpa only [← sq] using hcount)
    exact hcountR.symm
  have h := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  change (2 * (((A k + A k).filter (fun s => s % m = i)).card : ℝ) / (N k : ℝ)) /
      (2 * ((A k + A k).card : ℝ) / (N k : ℝ)) = _
  rw [div_div_div_cancel_right₀ hk.ne']
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/--
**Erdős Problem 154 in a strengthened fixed-modulus form, as a statement.** The following holds for
every natural number $m \ge 2$, every sequence $(N_k)$ of natural numbers with $N_k \to \infty$ and
every sequence of finite Sidon sets $A_k \subseteq \{0, \dots, N_k\}$ with
$|A_k| / \sqrt{N_k} \to 1$, and for every residue $i < m$: the proportion of the elements of the
sumset $A_k + A_k = \{a + b : a, b \in A_k\}$ that are congruent to $i$ modulo $m$ tends to $1/m$,
and the number of elements of $A_k$ congruent to $i$ modulo $m$, divided by $\sqrt{N_k}$, tends to
$1/m$.

erdosproblems.com/154 states: "Lindström [Li98] has shown this is true for $A$ itself, subsequently
strengthened by Kolountzakis [Ko99]. It follows immediately using the Sidon property that $A+A$ is
similarly well-distributed."

As of 7 December 2026, the Lean statement `conjecture_holds` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The problem is solved in the form of this Lean statement only.

Source: T. F. Bloom, Erdős Problems, Problem #154, https://www.erdosproblems.com/154 (status record:
teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines
2845–2849, informal status "proved", last update 2026-02-06); B. Lindström, Well distribution of
Sidon sets in residue classes, J. Number Theory 69 (1998), 197–200,
https://doi.org/10.1006/jnth.1997.2217; M. N. Kolountzakis, On the uniform distribution in residue
classes of dense sets of integers with distinct sums, J. Number Theory 76 (1999), 147–153,
https://doi.org/10.1006/jnth.1998.2351.
-/
public theorem conjecture_holds : conjecture := by
  constructor
  · intro m hm N A hN hAN hA hdense i hi
    exact sumset_limit m (by omega) N A hN hAN hA hdense i hi
  · intro m hm N A hN hAN hA hdense i hi
    exact lindstrom_limit m (by omega) N A hN hAN hA hdense i hi

end MathlibExt.NumberTheory.ErdosProblem154Wanted
