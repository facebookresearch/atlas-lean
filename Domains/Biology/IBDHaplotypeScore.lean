/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith


/-!
# IBD haplotype score

The length-weighted score takes the larger haplotype contribution separately on each chromosome.
For nonnegative segment lengths and positive total shared length, `haplotypeScore_spec` proves
its bounds and characterizes equality and strict inequality at one.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094, equations
(1) and (2), section "Haplotype score classifier".
-/

@[expose] public section

namespace WantedExt.Biology.IBDHaplotypeScoreWanted

/-- Total genetic length of the shared IBD segments on chromosome `c` and haplotype `k`. The
shared segments, with IBD2 regions masked, form a finite set; each has a chromosome, a genetic
length and a haplotype label 0 or 1 of one individual from phased genotypes. -/
public noncomputable def haplotypeLength {Segment Chromosome : Type*} [Fintype Segment]
    [DecidableEq Chromosome] (chromosome : Segment → Chromosome) (length : Segment → ℝ)
    (haplotype : Segment → Fin 2) (c : Chromosome) (k : Fin 2) : ℝ :=
  ∑ s, if chromosome s = c ∧ haplotype s = k then length s else 0

/-- Length-weighted IBD haplotype score for one individual in a pair: the sum over chromosomes
`c` of the larger of the two haplotype lengths on `c`, divided by the total length of the shared
segments (`0` when that total is `0`). The maximum is taken separately on each chromosome because
haplotype labels are not coordinated across chromosomes. Williams et al. define it for the 22
autosomes as `h_i(ij) = Σ_{c=1}^{22} max[Σ_{s∈S_c} l_s 1(i_s = 0), Σ_{s∈S_c} l_s 1(i_s = 1)] /
Σ_{s∈S} l_s` (equation (2)).
Source: Williams et al., *Genetics* (2025), doi:10.1093/genetics/iyaf094, equations (1) and (2),
section "Haplotype score classifier". -/
public noncomputable def haplotypeScore {Segment Chromosome : Type*} [Fintype Segment]
    [Fintype Chromosome] [DecidableEq Chromosome] (chromosome : Segment → Chromosome)
    (length : Segment → ℝ) (haplotype : Segment → Fin 2) : ℝ :=
  (∑ c, max (haplotypeLength chromosome length haplotype c 0)
    (haplotypeLength chromosome length haplotype c 1)) / ∑ s, length s

/-- **IBD haplotype score and its single-haplotype criterion.** For finitely many shared IBD
segments from phased genotypes with IBD2 masked, nonnegative genetic lengths and positive total
shared length, the score lies in `[1/2, 1]`. It equals `1` exactly when, on every chromosome,
one haplotype's shared length is zero; it is below `1` exactly when some chromosome has positive
shared length on both haplotypes. The positivity hypothesis excludes an undefined normalization.

Under error-free phasing the source expects half-siblings to satisfy the single-haplotype
condition for each member, so both scores are `1`. The younger member of a grandparent–grandchild
or avuncular pair also satisfies it. The older member has score below `1` when both haplotypes
contribute on a chromosome, but has score `1` if each chromosome's shared IBD occupies a single
haplotype. Apply the statement
to the two individuals' separate label maps on the same segments, chromosomes and lengths.

These are deterministic conditions, not a pedigree probability model: relationship classification
and generation orientation are tendencies, not certainties. The source's reported orientation
accuracy above 98% for grandparent–grandchild and avuncular pairs in the Himba, and errors mostly
at near-zero score differences, are empirical observations.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094. The score
is defined in equations (1) and (2), section "Haplotype score classifier"; the range and the
criterion follow from that definition. -/
public theorem haplotypeScore_spec {Segment Chromosome : Type*} [Fintype Segment]
    [Fintype Chromosome] [DecidableEq Chromosome] (chromosome : Segment → Chromosome)
    (length : Segment → ℝ) (hLength : ∀ s, 0 ≤ length s) (hTotal : 0 < ∑ s, length s)
    (haplotype : Segment → Fin 2) :
    ((1 / 2 : ℝ) ≤ haplotypeScore chromosome length haplotype ∧
      haplotypeScore chromosome length haplotype ≤ 1) ∧
    (haplotypeScore chromosome length haplotype = 1 ↔
      ∀ c, haplotypeLength chromosome length haplotype c 0 = 0 ∨
        haplotypeLength chromosome length haplotype c 1 = 0) ∧
    (haplotypeScore chromosome length haplotype < 1 ↔
      ∃ c, 0 < haplotypeLength chromosome length haplotype c 0 ∧
        0 < haplotypeLength chromosome length haplotype c 1) := by
  classical
  let a := fun c ↦ haplotypeLength chromosome length haplotype c 0
  let b := fun c ↦ haplotypeLength chromosome length haplotype c 1
  have hnonneg (c : Chromosome) (k : Fin 2) :
      0 ≤ haplotypeLength chromosome length haplotype c k := by
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact hLength s
    · exact le_rfl
  have ha (c : Chromosome) : 0 ≤ a c := hnonneg c 0
  have hb (c : Chromosome) : 0 ≤ b c := hnonneg c 1
  have hsum : (∑ c, (a c + b c)) = ∑ s, length s := by
    simp only [a, b, haplotypeLength, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    have hk : haplotype s = 0 ∨ haplotype s = 1 :=
      Fin.cases (Or.inl rfl) (fun i ↦ Fin.cases (Or.inr rfl) (fun j ↦ Fin.elim0 j) i) (haplotype s)
    rcases hk with hk | hk <;> simp [hk]
  have hpoint (c : Chromosome) : max (a c) (b c) ≤ a c + b c :=
    max_le (le_add_of_nonneg_right (hb c)) (le_add_of_nonneg_left (ha c))
  have hupper : (∑ c, max (a c) (b c)) ≤ ∑ s, length s := by
    rw [← hsum]
    exact Finset.sum_le_sum fun c _ ↦ hpoint c
  have hlower : (∑ s, length s) ≤ 2 * ∑ c, max (a c) (b c) := by
    have h₀ := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ le_max_left (a c) (b c))
    have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ le_max_right (a c) (b c))
    rw [Finset.sum_add_distrib] at hsum
    linarith
  have heq : (∑ c, max (a c) (b c)) = (∑ s, length s) ↔
      ∀ c, a c = 0 ∨ b c = 0 := by
    rw [← hsum, Finset.sum_eq_sum_iff_of_le (fun c _ ↦ hpoint c)]
    simp only [Finset.mem_univ, forall_const]
    constructor
    · intro h c
      have hc := h c
      rcases le_total (a c) (b c) with hle | hle
      · rw [max_eq_right hle] at hc
        left
        linarith
      · rw [max_eq_left hle] at hc
        right
        linarith
    · intro h c
      rcases h c with hc | hc
      · simp [hc, hb c]
      · simp [hc, ha c]
  have hscore_le : haplotypeScore chromosome length haplotype ≤ 1 :=
    (div_le_one hTotal).2 hupper
  have hscore_eq : haplotypeScore chromosome length haplotype = 1 ↔
      ∀ c, a c = 0 ∨ b c = 0 := by
    change (∑ c, max (a c) (b c)) / (∑ s, length s) = 1 ↔ _
    rw [div_eq_one_iff_eq hTotal.ne', heq]
  refine ⟨⟨?_, hscore_le⟩, hscore_eq, ?_⟩
  · change (1 / 2 : ℝ) ≤ (∑ c, max (a c) (b c)) / (∑ s, length s)
    apply (le_div_iff₀ hTotal).2
    linarith
  · change haplotypeScore chromosome length haplotype < 1 ↔
      ∃ c, 0 < a c ∧ 0 < b c
    constructor
    · intro hlt
      have hnot : ¬ ∀ c, a c = 0 ∨ b c = 0 := by
        intro h
        exact (ne_of_lt hlt) (hscore_eq.2 h)
      push Not at hnot
      obtain ⟨c, h₀, h₁⟩ := hnot
      exact ⟨c, lt_of_le_of_ne (ha c) (Ne.symm h₀),
        lt_of_le_of_ne (hb c) (Ne.symm h₁)⟩
    · rintro ⟨c, h₀, h₁⟩
      apply lt_of_le_of_ne hscore_le
      intro h
      rcases hscore_eq.1 h c with hc | hc
      · exact h₀.ne' hc
      · exact h₁.ne' hc

end WantedExt.Biology.IBDHaplotypeScoreWanted
