/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Order.Partition.Finpartition
public import PhyslibExt.Chemistry.FiniteEnsembles
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Entropy deficit of codon usage as a Kullback divergence

Let `α` and `β` be partitions of a finite set `s` with `β` finer than `α`. In the application `s`
is the set of sense codons, `α` groups them by the amino acid they encode, and `β` is a finer
grouping into codon classes; the discrete partition into single codons is Mathlib's `⊥`. Fix
weights `q = (q_A)_{A ∈ α}` with `q_A > 0` and `∑_A q_A = 1`, the amino-acid distribution. A
distribution `r = (r_B)_{B ∈ β}` extends `q` when `r_B ≥ 0` and `∑_{B ⊆ A} r_B = q_A` for every
atom `A` of `α`. Entropies are Shannon entropies in nats, `h(p) = -∑ p_i * log p_i`, with
`0 * log 0 = 0` (`Chemistry.FiniteEnsembles.shannonEntropy`).

`entropyDeficit` defines the number `N^β(A)` of atoms of `β` inside an atom `A` of `α`
(`entropyDeficit.atomCount`), the uniform extension `r^M`, which spreads `q_A` evenly over the
atoms of `β` inside `A` (`entropyDeficit.uniformExtension`), and the entropy deficit
`Δ^q(β, r) = h(β, r^M) - h(β, r)`.

## Main results

`entropyDeficit_eq_klDiv` states, for `β ≤ α`, `q_A > 0` and `∑_A q_A = 1`:

* `r^M_B = q_A / N^β(A)` for every atom `B ⊆ A` of `β`; `r^M` is positive, extends `q`, and
  `h(β, r^M) = ∑_A q_A * log N^β(A) + h(α, q)`;
* for every extension `r` of `q`: `h(β, r) ≤ h(β, r^M)`; the conditional entropy
  `h(β, r) - h(α, q)` equals `-∑_A q_A * ∑_{B ⊆ A} (r_B / q_A) * log (r_B / q_A)`;
  `Δ^q(β, r) = ∑_A q_A * log N^β(A) - (h(β, r) - h(α, q))`;
  `0 ≤ Δ^q(β, r) ≤ ∑_A q_A * log N^β(A)`, with `Δ^q(β, r) = 0` exactly when `r` is constant on
  the atoms of `β` inside each atom of `α`, and equality on the right exactly when each atom of
  `α` contains exactly one atom `B` of `β` with `r_B > 0`;
* the Kullback representation `Δ^q(β, r) = ∑_B r_B * log (r_B / r^M_B)`; this is Mathlib's
  `InformationTheory.klDiv` of the measures `∑_B r_B • δ_B` and `∑_B r^M_B • δ_B` on the atoms of
  `β`, for any σ-algebra there with measurable singletons, as an equality in `[0, ∞]`;
* the χ² divergence `∑_B r^M_B * (r_B / r^M_B - 1) ^ 2` equals
  `∑_A q_A * N^β(A) * hz_A(β) - 1`, with the homozygosity `hz_A(β) = ∑_{B ⊆ A} (r_B / q_A) ^ 2`,
  and `Δ^q(β, r) ≤ ∑_A q_A * N^β(A) * hz_A(β) - 1`.

The hypothesis `β ≤ α` includes `β = α`: a strict refinement is not assumed.

## Implementation notes

The weights are functions on the atoms, `q : α.parts → ℝ` and `r : β.parts → ℝ`, and the sums
over the atoms of `β` inside `A` are sums over `B` with `B.1 ⊆ A.1`. The uniform extension is
defined as the sum of `q_A / N^β(A)` over the atoms `A` of `α` that contain `B`; when `β ≤ α`
there is exactly one such atom. Nonnegativity of the deficit and the case `Δ^q(β, r) = 0` are
Gibbs' inequality and its equality case, `Chemistry.FiniteEnsembles.sum_mul_log_div_nonneg` and
`Chemistry.FiniteEnsembles.sum_mul_log_div_eq_zero_iff`; the χ² bound is `log x ≤ x - 1`.

## References

* A. Hart and S. Martínez, *An entropy-based technique for classifying bacterial chromosomes
  according to synonymous codon usage*, arXiv:1510.04180 (2015), Section 2 and Proposition 1
  (Section 2.1). <https://doi.org/10.48550/arXiv.1510.04180>
-/

@[expose] public section

namespace Domains.Biology.Omics.CodonUsageEntropyDeficit

open Finset Real MeasureTheory
open Chemistry.FiniteEnsembles (shannonEntropy)

variable {I : Type*} [DecidableEq I] {s : Finset I}

/-- **Entropy deficit of codon usage** (Hart and Martínez 2015, Section 2, Eq. (3)). Let `α` and
`β` be partitions of a finite set `s`, `q = (q_A)_{A ∈ α}` real weights on the atoms of `α` and
`r = (r_B)_{B ∈ β}` real weights on the atoms of `β`. For a finite set `A`, `N^β(A)` is the number
of atoms of `β` contained in `A` (`atomCount`). The uniform extension of `q` gives the atom `B` of
`β` the weight `r^M_B = ∑_{A ∈ α, B ⊆ A} q_A / N^β(A)`, the sum over the atoms `A` of `α` that
contain `B` (`uniformExtension`). The entropy deficit of `r` is
`Δ^q(β, r) = h(β, r^M) - h(β, r)`, where `h(β, p) = -∑_{B ∈ β} p_B * log p_B` is the Shannon
entropy in nats (`Chemistry.FiniteEnsembles.shannonEntropy`), with Mathlib's `Real.log`, so that
`0 * log 0 = 0`.

In the source, `s` is the set of sense codons, `α` groups them by the amino acid they encode, `q`
is the amino-acid distribution and `r` a distribution on the atoms of `β` that extends it; the
codon-usage statistic `Δ` is the case of the discrete partition of `s` into single codons.

Source: A. Hart and S. Martínez, "An entropy-based technique for classifying bacterial chromosomes
according to synonymous codon usage", arXiv:1510.04180 (2015), Section 2. -/
noncomputable def entropyDeficit (α β : Finpartition s) (q : α.parts → ℝ) (r : β.parts → ℝ) : ℝ :=
  shannonEntropy (uniformExtension α β q) - shannonEntropy r
where
  /-- The number `N^β(A)` of atoms of `β` contained in the finite set `A`. -/
  atomCount (β : Finpartition s) (A : Finset I) : ℕ := #{B : β.parts | B.1 ⊆ A}
  /-- The **uniform extension** of the weights `q` on the atoms of `α`: the atom `B` of `β` gets
  `r^M_B = ∑_{A ∈ α, B ⊆ A} q_A / N^β(A)`, the sum over the atoms `A` of `α` that contain `B`. -/
  uniformExtension (α β : Finpartition s) (q : α.parts → ℝ) (B : β.parts) : ℝ :=
    ∑ A with B.1 ⊆ A.1, q A / atomCount β A

open entropyDeficit

section Refinement

variable {α β : Finpartition s}

-- When `β` refines `α`, each atom of `β` lies in exactly one atom of `α`.
private lemma existsUnique_subset (hβα : β ≤ α) (B : β.parts) :
    ∃! A : α.parts, B.1 ⊆ A.1 := by
  obtain ⟨A, hA, hBA⟩ := hβα B.2
  refine ⟨⟨A, hA⟩, hBA, fun A' hA' => ?_⟩
  obtain ⟨b, hb⟩ := β.nonempty_of_mem_parts B.2
  exact Subtype.ext (α.eq_of_mem_parts A'.2 hA (hA' hb) (hBA hb))

-- The atom of `α` that contains the atom `B` of `β`.
private noncomputable def up (hβα : β ≤ α) (B : β.parts) : α.parts :=
  (existsUnique_subset hβα B).exists.choose

private lemma subset_iff_up_eq (hβα : β ≤ α) (B : β.parts) (A : α.parts) :
    B.1 ⊆ A.1 ↔ up hβα B = A :=
  ⟨fun h => (existsUnique_subset hβα B).unique (existsUnique_subset hβα B).exists.choose_spec h,
    fun h => h ▸ (existsUnique_subset hβα B).exists.choose_spec⟩

-- Summing over the atoms of `α`, and within each over the atoms of `β` it contains, sums over
-- the atoms of `β`.
private lemma sum_sum_subset (hβα : β ≤ α) {M : Type*} [AddCommMonoid M] (f : β.parts → M) :
    ∑ A : α.parts, ∑ B with B.1 ⊆ A.1, f B = ∑ B, f B := by
  simp only [subset_iff_up_eq hβα]
  exact Finset.sum_fiberwise univ (up hβα) f

private lemma atomCount_pos (hβα : β ≤ α) (A : α.parts) : 0 < atomCount β A := by
  obtain ⟨B, hB, hBA⟩ := Finpartition.exists_le_of_le hβα A.2
  exact Finset.card_pos.mpr ⟨⟨B, hB⟩, by simpa using hBA⟩

private lemma atomCount_real_pos (hβα : β ≤ α) (A : α.parts) : (0 : ℝ) < atomCount β A := by
  exact_mod_cast atomCount_pos hβα A

private lemma sum_const_subset {M : Type*} [AddCommMonoid M] (A : α.parts) (c : M) :
    ∑ B : β.parts with B.1 ⊆ A.1, c = atomCount β A • c := by
  rw [Finset.sum_const]
  rfl

private lemma uniformExtension_of_subset (hβα : β ≤ α) (q : α.parts → ℝ) {A : α.parts}
    {B : β.parts} (h : B.1 ⊆ A.1) :
    uniformExtension α β q B = q A / atomCount β A := by
  rw [uniformExtension]
  have hA : (univ.filter fun A' : α.parts => B.1 ⊆ A'.1) = {A} := by
    ext A'
    simp only [mem_filter, mem_univ, true_and, mem_singleton, subset_iff_up_eq hβα]
    rw [(subset_iff_up_eq hβα B A).mp h, eq_comm]
  rw [hA, Finset.sum_singleton]

private lemma uniformExtension_pos (hβα : β ≤ α) {q : α.parts → ℝ} (hq : ∀ A, 0 < q A)
    (B : β.parts) : 0 < uniformExtension α β q B := by
  rw [uniformExtension_of_subset hβα q ((subset_iff_up_eq hβα B _).mpr rfl)]
  exact div_pos (hq _) (atomCount_real_pos hβα _)

private lemma sum_uniformExtension (hβα : β ≤ α) (q : α.parts → ℝ) (A : α.parts) :
    ∑ B with B.1 ⊆ A.1, uniformExtension α β q B = q A := by
  rw [Finset.sum_congr rfl fun B hB =>
      uniformExtension_of_subset hβα q (mem_filter.mp hB).2, sum_const_subset, nsmul_eq_mul]
  field_simp [(atomCount_real_pos hβα A).ne']

-- The weights of an extension sum to `1`.
private lemma sum_eq_one_of_extends (hβα : β ≤ α) {q : α.parts → ℝ} (hq1 : ∑ A, q A = 1)
    {r : β.parts → ℝ} (hrq : ∀ A : α.parts, ∑ B with B.1 ⊆ A.1, r B = q A) :
    ∑ B, r B = 1 := by
  rw [← sum_sum_subset hβα, Finset.sum_congr rfl fun A _ => hrq A, hq1]

-- An extension gives each atom `B ⊆ A` of `β` at most the weight `q_A`.
private lemma le_of_extends {q : α.parts → ℝ} {r : β.parts → ℝ} (hr : ∀ B, 0 ≤ r B)
    (hrq : ∀ A : α.parts, ∑ B with B.1 ⊆ A.1, r B = q A) {A : α.parts} {B : β.parts}
    (h : B.1 ⊆ A.1) : r B ≤ q A := by
  rw [← hrq A]
  exact Finset.single_le_sum (fun B' _ => hr B') (mem_filter.mpr ⟨mem_univ B, h⟩)

-- The conditional entropy of an extension.
private lemma shannonEntropy_sub_shannonEntropy (hβα : β ≤ α) {q : α.parts → ℝ}
    (hq : ∀ A, 0 < q A) {r : β.parts → ℝ} (hrq : ∀ A : α.parts, ∑ B with B.1 ⊆ A.1, r B = q A) :
    shannonEntropy r - shannonEntropy q =
      -∑ A, q A * ∑ B with B.1 ⊆ A.1, r B / q A * log (r B / q A) := by
  have key (A : α.parts) : q A * ∑ B with B.1 ⊆ A.1, r B / q A * log (r B / q A) =
      ∑ B with B.1 ⊆ A.1, r B * log (r B) - q A * log (q A) := by
    have hqA := (hq A).ne'
    have hterm (B : β.parts) :
        q A * (r B / q A * log (r B / q A)) = r B * log (r B) - r B * log (q A) := by
      rcases eq_or_ne (r B) 0 with h | h
      · simp [h]
      · rw [log_div h hqA]
        field_simp
    rw [Finset.mul_sum, Finset.sum_congr rfl fun B _ => hterm B, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hrq A]
  simp only [shannonEntropy]
  rw [Finset.sum_congr rfl fun A _ => key A, Finset.sum_sub_distrib,
    sum_sum_subset hβα fun B => r B * log (r B)]
  ring

private lemma shannonEntropy_uniformExtension (hβα : β ≤ α) {q : α.parts → ℝ}
    (hq : ∀ A, 0 < q A) :
    shannonEntropy (uniformExtension α β q) =
      ∑ A, q A * log (atomCount β A) + shannonEntropy q := by
  have h := shannonEntropy_sub_shannonEntropy hβα hq (sum_uniformExtension hβα q)
  have inner (A : α.parts) :
      q A * ∑ B with B.1 ⊆ A.1,
        uniformExtension α β q B / q A * log (uniformExtension α β q B / q A) =
        -(q A * log (atomCount β A)) := by
    have hN := (atomCount_real_pos hβα A).ne'
    have hqA := (hq A).ne'
    have hterm : ∀ B ∈ univ.filter (fun B : β.parts => B.1 ⊆ A.1),
        uniformExtension α β q B / q A * log (uniformExtension α β q B / q A) =
          (atomCount β A : ℝ)⁻¹ * log ((atomCount β A : ℝ)⁻¹) := by
      intro B hB
      rw [uniformExtension_of_subset hβα q (mem_filter.mp hB).2]
      have : q A / (atomCount β A : ℝ) / q A = (atomCount β A : ℝ)⁻¹ := by
        field_simp
      rw [this]
    rw [Finset.sum_congr rfl hterm, sum_const_subset, nsmul_eq_mul, log_inv]
    field_simp
  rw [Finset.sum_congr rfl fun A _ => inner A, Finset.sum_neg_distrib, neg_neg] at h
  linarith

-- The Kullback–Leibler sum of an extension against the uniform extension.
private lemma sum_mul_log_div_uniformExtension (hβα : β ≤ α) {q : α.parts → ℝ}
    (hq : ∀ A, 0 < q A) {r : β.parts → ℝ} (hrq : ∀ A : α.parts, ∑ B with B.1 ⊆ A.1, r B = q A) :
    ∑ B, r B * log (r B / uniformExtension α β q B) =
      shannonEntropy (uniformExtension α β q) - shannonEntropy r := by
  have term (A : α.parts) : ∀ B ∈ univ.filter (fun B : β.parts => B.1 ⊆ A.1),
      r B * log (r B / uniformExtension α β q B) =
        q A * (r B / q A * log (r B / q A)) + r B * log (atomCount β A) := by
    intro B hB
    rw [uniformExtension_of_subset hβα q (mem_filter.mp hB).2]
    have hqA := (hq A).ne'
    have hN := (atomCount_real_pos hβα A).ne'
    rcases eq_or_ne (r B) 0 with h | h
    · simp [h]
    · rw [div_div_eq_mul_div, log_div (mul_ne_zero h hN) hqA, log_mul h hN, log_div h hqA]
      field_simp
      ring
  rw [← sum_sum_subset hβα, Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl (term A)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hrq]
  rw [shannonEntropy_uniformExtension hβα hq]
  have h := shannonEntropy_sub_shannonEntropy hβα hq hrq
  linarith

-- The sum of `r_B ^ 2 / r^M_B`, written with the homozygosities.
private lemma sum_sq_div_uniformExtension (hβα : β ≤ α) {q : α.parts → ℝ} (hq : ∀ A, 0 < q A)
    (r : β.parts → ℝ) :
    ∑ B, r B ^ 2 / uniformExtension α β q B =
      ∑ A, q A * atomCount β A * ∑ B with B.1 ⊆ A.1, (r B / q A) ^ 2 := by
  rw [← sum_sum_subset hβα]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [uniformExtension_of_subset hβα q (mem_filter.mp hB).2]
  have hqA := (hq A).ne'
  have hN := (atomCount_real_pos hβα A).ne'
  field_simp

-- A term `x * log x` with `x = r_B / q_A` vanishes exactly when `r_B = 0` or `r_B = q_A`.
private lemma div_mul_log_div_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a / b * log (a / b) = 0 ↔ a = 0 ∨ a = b := by
  constructor
  · intro h
    rcases ha.eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · have hx : 0 < a / b := div_pos hpos hb
      have h1 := eq_one_of_pos_of_log_eq_zero hx ((mul_eq_zero.mp h).resolve_left hx.ne')
      exact Or.inr ((div_eq_one_iff_eq hb.ne').mp h1)
  · rintro (h | h)
    · simp [h]
    · simp [h, hb.ne']

-- Within one atom `A` of `α`, an extension takes only the values `0` and `q_A` on the atoms of
-- `β` inside `A` exactly when exactly one of them has positive weight.
private lemma forall_eq_zero_or_eq_iff {q : α.parts → ℝ} (hq : ∀ A, 0 < q A) {r : β.parts → ℝ}
    (hr : ∀ B, 0 ≤ r B) (hrq : ∀ A : α.parts, ∑ B with B.1 ⊆ A.1, r B = q A) (A : α.parts) :
    (∀ B : β.parts, B.1 ⊆ A.1 → r B = 0 ∨ r B = q A) ↔
      ∃! B : β.parts, B.1 ⊆ A.1 ∧ 0 < r B := by
  constructor
  · intro h
    have hex : ∃ B : β.parts, B.1 ⊆ A.1 ∧ 0 < r B := by
      by_contra hne
      have h0 : ∑ B with B.1 ⊆ A.1, r B = 0 :=
        Finset.sum_eq_zero fun B hB => le_antisymm
          (not_lt.mp fun h => hne ⟨B, (mem_filter.mp hB).2, h⟩) (hr B)
      rw [hrq A] at h0
      exact (hq A).ne' h0
    obtain ⟨B₀, hB₀A, hB₀⟩ := hex
    refine ⟨B₀, ⟨hB₀A, hB₀⟩, fun B hB => ?_⟩
    by_contra hne
    have hpair : r B + r B₀ ≤ ∑ B' with B'.1 ⊆ A.1, r B' := by
      have hsub : ({B, B₀} : Finset β.parts) ⊆ univ.filter fun B' : β.parts => B'.1 ⊆ A.1 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨mem_univ _, hB.1⟩
        · rw [mem_singleton.mp hx]
          exact mem_filter.mpr ⟨mem_univ _, hB₀A⟩
      have h := Finset.sum_le_sum_of_subset_of_nonneg hsub fun B' _ _ => hr B'
      rwa [Finset.sum_pair hne] at h
    rw [hrq A, (h B hB.1).resolve_left hB.2.ne', (h B₀ hB₀A).resolve_left hB₀.ne'] at hpair
    linarith [hq A]
  · rintro ⟨B₀, ⟨hB₀A, -⟩, huniq⟩ B hBA
    have hzero : ∀ B' ∈ univ.filter (fun B' : β.parts => B'.1 ⊆ A.1), B' ≠ B₀ → r B' = 0 := by
      intro B' hB' hne
      by_contra hpos
      exact hne (huniq B' ⟨(mem_filter.mp hB').2, lt_of_le_of_ne (hr B') (Ne.symm hpos)⟩)
    by_cases hB : B = B₀
    · right
      rw [← hrq A, Finset.sum_eq_single_of_mem B₀ (mem_filter.mpr ⟨mem_univ _, hB₀A⟩) hzero, hB]
    · exact Or.inl (hzero B (mem_filter.mpr ⟨mem_univ _, hBA⟩) hB)

end Refinement

section DiracSum

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma diracSum_singleton (p : ι → ℝ) (i : ι) :
    (∑ j, ENNReal.ofReal (p j) • Measure.dirac j) {i} = ENNReal.ofReal (p i) := by
  classical
  simp [Set.indicator_apply]

omit [MeasurableSingletonClass ι] in
private lemma diracSum_univ {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∑ j, ENNReal.ofReal (p j) • Measure.dirac j) Set.univ = 1 := by
  simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, hp1, ENNReal.ofReal_one]

omit [MeasurableSingletonClass ι] in
private lemma isFiniteMeasure_diracSum (p : ι → ℝ) :
    IsFiniteMeasure (∑ j, ENNReal.ofReal (p j) • Measure.dirac j) :=
  ⟨by simp [ENNReal.sum_lt_top]⟩

-- The Kullback–Leibler divergence of two such measures, the second with positive weights.
private lemma klDiv_diracSum {p m : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hm : ∀ i, 0 < m i) (hm1 : ∑ i, m i = 1) :
    InformationTheory.klDiv (∑ j, ENNReal.ofReal (p j) • Measure.dirac j)
      (∑ j, ENNReal.ofReal (m j) • Measure.dirac j) =
        ENNReal.ofReal (∑ i, p i * log (p i / m i)) := by
  have := isFiniteMeasure_diracSum p
  have := isFiniteMeasure_diracSum m
  have hac : (∑ j, ENNReal.ofReal (p j) • Measure.dirac j) ≪
      ∑ j, ENNReal.ofReal (m j) • Measure.dirac j := by
    intro S hS
    have hempty : S = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have h1 := measure_mono (μ := ∑ j, ENNReal.ofReal (m j) • Measure.dirac j)
        (Set.singleton_subset_iff.mpr hi)
      rw [hS, diracSum_singleton] at h1
      exact (ENNReal.ofReal_pos.mpr (hm i)).ne' (nonpos_iff_eq_zero.mp h1)
    rw [hempty, measure_empty]
  rw [← ENNReal.ofReal_toReal (InformationTheory.klDiv_ne_top hac Integrable.of_finite),
    InformationTheory.toReal_klDiv_eq_sum hac
      (by rw [diracSum_univ hp hp1, diracSum_univ (fun i => (hm i).le) hm1])]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [measureReal_def, diracSum_singleton, ENNReal.toReal_ofReal (hp i),
    ENNReal.toReal_ofReal (hm i).le]

end DiracSum

/-- **Entropy deficit of codon usage as a Kullback divergence** (Hart and Martínez 2015,
Proposition 1). Let `α` and `β` be partitions of a finite set `s` with `β` finer than `α`
(`β ≤ α`; a strict refinement is not needed). For an atom `A` of `α` let `N^β(A)` be the number of
atoms of `β` inside `A`, and let `q = (q_A)_{A ∈ α}` satisfy `q_A > 0` and `∑_A q_A = 1`. Write
`h(α, q) = -∑_A q_A * log q_A` and `h(β, p) = -∑_B p_B * log p_B` for the Shannon entropies in
nats (`Chemistry.FiniteEnsembles.shannonEntropy`), with `0 * log 0 = 0`, `r^M` for the uniform
extension of `q` (`entropyDeficit.uniformExtension`) and `Δ^q(β, r) = h(β, r^M) - h(β, r)`
(`entropyDeficit`). Then:

* `r^M_B = q_A / N^β(A)` for every atom `B` of `β` inside an atom `A` of `α`; `r^M_B > 0`;
  `∑_{B ⊆ A} r^M_B = q_A` for every `A`; and `h(β, r^M) = ∑_A q_A * log N^β(A) + h(α, q)`.

Let `r = (r_B)_{B ∈ β}` extend `q`: `r_B ≥ 0` for every `B` and `∑_{B ⊆ A} r_B = q_A` for every
`A`. Then:

* `h(β, r) ≤ h(β, r^M)`;
* `h(β, r) - h(α, q) = -∑_A q_A * ∑_{B ⊆ A} (r_B / q_A) * log (r_B / q_A)`;
* `Δ^q(β, r) = ∑_A q_A * log N^β(A) - (h(β, r) - h(α, q))`;
* `0 ≤ Δ^q(β, r)` and `Δ^q(β, r) ≤ ∑_A q_A * log N^β(A)`;
* `Δ^q(β, r) = 0` if and only if `r_B = r_{B'}` for all atoms `B` and `B'` of `β` inside the same
  atom of `α`;
* `Δ^q(β, r) = ∑_A q_A * log N^β(A)` if and only if every atom `A` of `α` contains exactly one atom
  `B` of `β` with `r_B > 0`;
* `Δ^q(β, r) = ∑_B r_B * log (r_B / r^M_B)`;
* for every σ-algebra on the atoms of `β` in which singletons are measurable, Mathlib's
  Kullback–Leibler divergence of the measures `μ_r = ∑_B r_B • δ_B` and
  `μ_{r^M} = ∑_B r^M_B • δ_B` is `KL(μ_r ‖ μ_{r^M}) = Δ^q(β, r)`, an equality in `[0, ∞]`;
* `∑_B r^M_B * (r_B / r^M_B - 1) ^ 2 = ∑_A q_A * N^β(A) * hz_A(β) - 1`, where
  `hz_A(β) = ∑_{B ⊆ A} (r_B / q_A) ^ 2` is the homozygosity of `A`;
* `Δ^q(β, r) ≤ ∑_A q_A * N^β(A) * hz_A(β) - 1`.

Source: A. Hart and S. Martínez, "An entropy-based technique for classifying bacterial chromosomes
according to synonymous codon usage", arXiv:1510.04180 (2015): Section 2 states the extension
property, entropy and maximality of `r^M`, the conditional entropy formula, the formula for
`Δ^q(β, r)`, and, for the discrete partition `β` of the codons, the bounds and their equality
cases; Proposition 1 states the Kullback representation; Section 2.1 states the χ² identity and the
bound by `∑_A q_A * N^β(A) * hz_A(β) - 1`. -/
theorem entropyDeficit_eq_klDiv (α β : Finpartition s) (hβα : β ≤ α) (q : α.parts → ℝ)
    (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1) :
    (∀ (A : α.parts) (B : β.parts), B.1 ⊆ A.1 →
      uniformExtension α β q B = q A / atomCount β A) ∧
    (∀ B, 0 < uniformExtension α β q B) ∧
    (∀ A, ∑ B with B.1 ⊆ A.1, uniformExtension α β q B = q A) ∧
    shannonEntropy (uniformExtension α β q) =
      ∑ A, q A * log (atomCount β A) + shannonEntropy q ∧
    ∀ r : β.parts → ℝ, (∀ B, 0 ≤ r B) → (∀ A, ∑ B with B.1 ⊆ A.1, r B = q A) →
      shannonEntropy r ≤ shannonEntropy (uniformExtension α β q) ∧
      shannonEntropy r - shannonEntropy q =
        -∑ A, q A * ∑ B with B.1 ⊆ A.1, r B / q A * log (r B / q A) ∧
      entropyDeficit α β q r =
        ∑ A, q A * log (atomCount β A) - (shannonEntropy r - shannonEntropy q) ∧
      0 ≤ entropyDeficit α β q r ∧
      entropyDeficit α β q r ≤ ∑ A, q A * log (atomCount β A) ∧
      (entropyDeficit α β q r = 0 ↔
        ∀ (A : α.parts) (B B' : β.parts), B.1 ⊆ A.1 → B'.1 ⊆ A.1 → r B = r B') ∧
      (entropyDeficit α β q r = ∑ A, q A * log (atomCount β A) ↔
        ∀ A : α.parts, ∃! B : β.parts, B.1 ⊆ A.1 ∧ 0 < r B) ∧
      entropyDeficit α β q r = ∑ B, r B * log (r B / uniformExtension α β q B) ∧
      (∀ [MeasurableSpace β.parts] [MeasurableSingletonClass β.parts],
        InformationTheory.klDiv (∑ B, ENNReal.ofReal (r B) • Measure.dirac B)
          (∑ B, ENNReal.ofReal (uniformExtension α β q B) • Measure.dirac B) =
            ENNReal.ofReal (entropyDeficit α β q r)) ∧
      ∑ B, uniformExtension α β q B * (r B / uniformExtension α β q B - 1) ^ 2 =
        ∑ A, q A * atomCount β A * ∑ B with B.1 ⊆ A.1, (r B / q A) ^ 2 - 1 ∧
      entropyDeficit α β q r ≤
        ∑ A, q A * atomCount β A * ∑ B with B.1 ⊆ A.1, (r B / q A) ^ 2 - 1 := by
  have hrM_pos : ∀ B, 0 < uniformExtension α β q B := uniformExtension_pos hβα hq
  have hrM_sum : ∑ B, uniformExtension α β q B = 1 :=
    sum_eq_one_of_extends hβα hq1 (sum_uniformExtension hβα q)
  have hHM := shannonEntropy_uniformExtension (β := β) hβα hq
  refine ⟨fun A B h => uniformExtension_of_subset hβα q h, hrM_pos, sum_uniformExtension hβα q,
    hHM, fun r hr hrq => ?_⟩
  have hr_sum : ∑ B, r B = 1 := sum_eq_one_of_extends hβα hq1 hrq
  have hKL : entropyDeficit α β q r = ∑ B, r B * log (r B / uniformExtension α β q B) :=
    (sum_mul_log_div_uniformExtension hβα hq hrq).symm
  have hcond := shannonEntropy_sub_shannonEntropy hβα hq hrq
  have hdef : entropyDeficit α β q r =
      ∑ A, q A * log (atomCount β A) - (shannonEntropy r - shannonEntropy q) := by
    rw [entropyDeficit, hHM]
    ring
  -- Gibbs' inequality.
  have hgibbs : 0 ≤ entropyDeficit α β q r := by
    rw [hKL]
    exact Chemistry.FiniteEnsembles.sum_mul_log_div_nonneg hr hr_sum hrM_pos hrM_sum
  -- Each atom of `α` contributes a nonpositive term to `-(h(β, r) - h(α, q))`.
  have hterm_nonpos (A : α.parts) :
      q A * ∑ B with B.1 ⊆ A.1, r B / q A * log (r B / q A) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (hq A).le (Finset.sum_nonpos fun B hB => ?_)
    exact mul_log_nonpos (div_nonneg (hr B) (hq A).le)
      ((div_le_one (hq A)).mpr (le_of_extends hr hrq (mem_filter.mp hB).2))
  have hcond_nonneg : 0 ≤ shannonEntropy r - shannonEntropy q := by
    rw [hcond, neg_nonneg]
    exact Finset.sum_nonpos fun A _ => hterm_nonpos A
  have hsq := sum_sq_div_uniformExtension hβα hq r
  have hchi : ∑ B, uniformExtension α β q B * (r B / uniformExtension α β q B - 1) ^ 2 =
      ∑ A, q A * atomCount β A * ∑ B with B.1 ⊆ A.1, (r B / q A) ^ 2 - 1 := by
    have h (B : β.parts) : uniformExtension α β q B * (r B / uniformExtension α β q B - 1) ^ 2 =
        r B ^ 2 / uniformExtension α β q B - 2 * r B + uniformExtension α β q B := by
      have := (hrM_pos B).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun B _ => h B, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hr_sum, hrM_sum, hsq]
    ring
  refine ⟨?_, hcond, hdef, hgibbs, ?_, ?_, ?_, hKL, fun {_ _} => ?_, hchi, ?_⟩
  · have h := hgibbs
    rw [entropyDeficit] at h
    linarith
  · rw [hdef]
    linarith
  · rw [hKL, Chemistry.FiniteEnsembles.sum_mul_log_div_eq_zero_iff hr hr_sum hrM_pos hrM_sum]
    constructor
    · intro h A B B' hB hB'
      rw [h, uniformExtension_of_subset hβα q hB, uniformExtension_of_subset hβα q hB']
    · intro h
      funext B
      have hBA : B.1 ⊆ (up hβα B).1 := (subset_iff_up_eq hβα B _).mpr rfl
      rw [uniformExtension_of_subset hβα q hBA]
      have hsum : ∑ B' with B'.1 ⊆ (up hβα B).1, r B' = atomCount β (up hβα B) * r B := by
        rw [Finset.sum_congr rfl fun B' hB' => h _ B' B (mem_filter.mp hB').2 hBA,
          sum_const_subset, nsmul_eq_mul]
      rw [hrq] at hsum
      rw [hsum]
      field_simp [(atomCount_real_pos hβα (up hβα B)).ne']
  · have hc : entropyDeficit α β q r = ∑ A, q A * log (atomCount β A) ↔
        shannonEntropy r - shannonEntropy q = 0 := by
      rw [hdef]
      constructor <;> intro h <;> linarith
    rw [hc, hcond, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonpos fun A _ => hterm_nonpos A]
    simp only [mem_univ, true_implies]
    refine forall_congr' fun A => ?_
    rw [mul_eq_zero, or_iff_right (hq A).ne', ← forall_eq_zero_or_eq_iff hq hr hrq A,
      Finset.sum_eq_zero_iff_of_nonpos fun B hB => mul_log_nonpos (div_nonneg (hr B) (hq A).le)
        ((div_le_one (hq A)).mpr (le_of_extends hr hrq (mem_filter.mp hB).2))]
    simp only [mem_filter, mem_univ, true_and]
    exact forall_congr' fun B => forall_congr' fun _ => div_mul_log_div_eq_zero_iff (hr B) (hq A)
  · rw [hKL, klDiv_diracSum hr hr_sum hrM_pos hrM_sum]
  · rw [hKL, ← hsq]
    calc ∑ B, r B * log (r B / uniformExtension α β q B)
        ≤ ∑ B, (r B ^ 2 / uniformExtension α β q B - r B) := by
          refine Finset.sum_le_sum fun B _ => ?_
          rcases (hr B).eq_or_lt with h | h
          · rw [← h]
            simp
          · have hx : 0 < r B / uniformExtension α β q B := div_pos h (hrM_pos B)
            calc r B * log (r B / uniformExtension α β q B)
                ≤ r B * (r B / uniformExtension α β q B - 1) :=
                  mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) h.le
              _ = r B ^ 2 / uniformExtension α β q B - r B := by ring
      _ = ∑ B, r B ^ 2 / uniformExtension α β q B - 1 := by
          rw [Finset.sum_sub_distrib, hr_sum]

end Domains.Biology.Omics.CodonUsageEntropyDeficit
