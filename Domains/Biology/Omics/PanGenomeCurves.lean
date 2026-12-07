/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Pan-genome and core-genome size curves

A pan-genome analysis clusters the genes of `n` genomes into gene families and records which
families each genome contains. Adding the genomes one at a time, the number of families seen so
far traces the pan-genome curve and the number of families shared by all of them traces the
core-genome curve: N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome
analysis pipeline*, Scientific Reports 6 (2016), 24373 (doi:10.1038/srep24373), Methods,
“Pan-genome profile analysis” and “Pan-genome sequence extraction”.

## Model

The genomes form a finite type `G` with `n = Fintype.card G` elements and the gene families a
finite type `F`; `R g f` means that genome `g` contains at least one member of family `f`. For a
set `A` of genomes,

* `sizeCurves.pan R A = #{f | ∃ g ∈ A, R g f}`, the pan-genome size `pan(A)`, counts the families
  present in at least one genome of `A`;
* `sizeCurves.core R A = #{f | ∀ g ∈ A, R g f}`, the core-genome size `core(A)`, counts the
  families present in every genome of `A`.

Both are read for every set of genomes, with `pan(∅) = 0` and `core(∅) = Fintype.card F`, the
number of families. A family `f`
occurs in `m_f = sizeCurves.frequency R f` genomes; it is core when `m_f = n`, accessory when
`1 < m_f < n` and unique when `m_f = 1` (`sizeCurves.coreFamilies`,
`sizeCurves.accessoryFamilies`, `sizeCurves.uniqueFamilies`; for `n = 1` the core and the unique
families coincide). An ordering `σ : Fin n ≃ G` lists the genomes as `G_(i+1) = σ i`, so that its
first `k` genomes `{G_1, …, G_k}` are those `g` with `σ.symm g < k`. The pan- and core-genome
curves of `σ` send `k` to `pan {G_1, …, G_k}` and `core {G_1, …, G_k}`; `sizeCurves R σ k` is the
pair of their values, for every `k : ℕ`, with `{G_1, …, G_k}` empty for `k = 0` and all of `G` for
`k ≥ n`.

The definitions allow families absent from every genome, which a pan-genome analysis discards:
such a family has `m_f = 0` and, for `n ≥ 1`, is in none of the three classes. Of the results,
only the value of the pan curve at `k = n` (`sizeCurves.at_card`) assumes there are none, so that
`1 ≤ m_f ≤ n`; for `k ≥ 1`, such a family adds nothing to the expected pan- and core-genome
sizes.

## Main results

* `sizeCurves.monotone_antitone_increment`: along any ordering, the pan curve is monotone, the
  core curve is antitone, the core curve lies below the pan curve for `1 ≤ k ≤ n`, and the
  increment of the pan curve at step `k + 1` is the number of families of `G_(k+1)` absent from
  `G_1, …, G_k`.
* `sizeCurves.at_card`: if every family is present in some genome, the curves end at `k = n` at
  the number of families and the number of core families, whatever the ordering.
* `sizeCurves.expect_pan_core`: for `k ≤ n`, a uniformly random `k`-element set `A` of genomes
  has `𝔼 pan(A) = ∑ f, (1 - C(n - m_f, k) / C(n, k))` and `𝔼 core(A) = ∑ f, C(m_f, k) / C(n, k)`.
* `sizeCurves.expect_eq_of_spectrum_eq`: for `k ≥ 1`, these expectations depend on the data only
  through `n` and the gene family frequency spectrum `(#{f | m_f = j})_{j = 1, …, n}`.

The expectation over a uniformly random `k`-element set of genomes is the average
`𝔼 A ∈ powersetCard k univ, _` over the `C(n, k)` subsets of `G` of size `k`.
-/

@[expose] public section

namespace Domains.Biology.Omics.PanGenomeCurves

open Finset
open scoped BigOperators

variable {G F : Type*} [Fintype G] [Fintype F]

/-- **Pan-genome and core-genome size curves.** The genomes form a finite type `G` with
`n = Fintype.card G` elements and the gene families a finite type `F`, and `R g f` means that
genome `g` contains at least one member of family `f`. For a set `A` of genomes, the empty set
included,

* `sizeCurves.pan R A = #{f | ∃ g ∈ A, R g f}`, the pan-genome size `pan(A)`, counts the families
  present in at least one genome of `A`, so `pan(∅) = 0`;
* `sizeCurves.core R A = #{f | ∀ g ∈ A, R g f}`, the core-genome size `core(A)`, counts the
  families present in every genome of `A`, so `core(∅) = Fintype.card F`, the number of
  families.

A family `f` occurs in `m_f = sizeCurves.frequency R f = #{g | R g f}` genomes; it is core when
`m_f = n` (`sizeCurves.coreFamilies R`), accessory when `1 < m_f < n`
(`sizeCurves.accessoryFamilies R`) and unique when `m_f = 1` (`sizeCurves.uniqueFamilies R`). An
ordering `σ : Fin n ≃ G` lists the genomes as `G_(i+1) = σ i`, so that its first `k` genomes
`{G_1, …, G_k}` are those `g` with `σ.symm g < k`: none for `k = 0` and all of them for `k ≥ n`.
The pan- and core-genome curves of `σ` send `k` to `pan {G_1, …, G_k}` and `core {G_1, …, G_k}`,
and `sizeCurves R σ k` is the pair of their values at `k`, for every `k : ℕ`.

The definitions allow families absent from every genome, which a pan-genome analysis discards:
such a family has `m_f = 0` and, for `n ≥ 1`, is in none of the three classes. Of the results,
only the value of the pan curve at `k = n` (`sizeCurves.at_card`) assumes there are none, so that
`1 ≤ m_f ≤ n`.

N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis pipeline*,
Scientific Reports 6 (2016), 24373, Methods, “Pan-genome profile analysis” (the pan- and
core-genome sizes) and “Pan-genome sequence extraction” (core, accessory and unique families). -/
def sizeCurves (R : G → F → Prop) [DecidableRel R] {n : ℕ} (σ : Fin n ≃ G) (k : ℕ) : ℕ × ℕ :=
  (pan {g | (σ.symm g : ℕ) < k}, core {g | (σ.symm g : ℕ) < k})
where
  /-- The pan-genome size `pan(A) = #{f | ∃ g ∈ A, R g f}` of a set `A` of genomes: the number of
  gene families present in at least one genome of `A`, `0` for `A = ∅`. -/
  pan (A : Finset G) : ℕ := #{f | ∃ g ∈ A, R g f}
  /-- The core-genome size `core(A) = #{f | ∀ g ∈ A, R g f}` of a set `A` of genomes: the number
  of gene families present in every genome of `A`, all of them for `A = ∅`. -/
  core (A : Finset G) : ℕ := #{f | ∀ g ∈ A, R g f}
  /-- The frequency `m_f = #{g | R g f}` of a gene family `f`: the number of genomes that contain
  a member of it. -/
  frequency (f : F) : ℕ := #{g | R g f}
  /-- The core gene families, present in all `n` genomes: `m_f = n`. -/
  coreFamilies : Finset F := {f | frequency f = Fintype.card G}
  /-- The accessory gene families, present in more than one genome but not in all `n` of them:
  `1 < m_f < n`. -/
  accessoryFamilies : Finset F := {f | 1 < frequency f ∧ frequency f < Fintype.card G}
  /-- The unique gene families, or singletons, present in exactly one genome: `m_f = 1`. -/
  uniqueFamilies : Finset F := {f | frequency f = 1}

variable (R : G → F → Prop) [DecidableRel R] {n : ℕ} (σ : Fin n ≃ G)

@[simp]
theorem fst_sizeCurves (k : ℕ) :
    (sizeCurves R σ k).1 = sizeCurves.pan R {g | (σ.symm g : ℕ) < k} :=
  rfl

@[simp]
theorem snd_sizeCurves (k : ℕ) :
    (sizeCurves R σ k).2 = sizeCurves.core R {g | (σ.symm g : ℕ) < k} :=
  rfl

namespace sizeCurves

/-! ### The first genomes of an ordering -/

omit [Fintype F] in
private theorem firstGenomes_mono {a b : ℕ} (hab : a ≤ b) :
    univ.filter (fun g => (σ.symm g : ℕ) < a) ⊆ univ.filter (fun g => (σ.symm g : ℕ) < b) :=
  fun g hg => by
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    omega

omit [Fintype F] in
private theorem firstGenomes_of_le {k : ℕ} (hk : n ≤ k) :
    univ.filter (fun g => (σ.symm g : ℕ) < k) = univ :=
  filter_true_of_mem fun g _ => (σ.symm g).isLt.trans_le hk

omit [Fintype F] in
private theorem firstGenomes_succ [DecidableEq G] {k : ℕ} (hk : k < n) :
    univ.filter (fun g => (σ.symm g : ℕ) < k + 1) =
      insert (σ ⟨k, hk⟩) (univ.filter fun g => (σ.symm g : ℕ) < k) := by
  ext g
  rw [mem_insert, mem_filter, mem_filter, ← σ.symm_apply_eq, Fin.ext_iff, Fin.val_mk]
  simp only [mem_univ, true_and]
  omega

omit [Fintype F] in
private theorem firstGenomes_nonempty {k : ℕ} (h₁ : 1 ≤ k) (hk : k ≤ n) :
    (univ.filter fun g => (σ.symm g : ℕ) < k).Nonempty :=
  ⟨σ ⟨0, by omega⟩, by simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]; omega⟩

/-! ### Pan- and core-genome sizes -/

omit [Fintype G] in
theorem pan_mono : Monotone (pan R) := fun A B hAB =>
  card_le_card fun f hf => by
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    obtain ⟨g, hg, h⟩ := hf
    exact ⟨g, hAB hg, h⟩

omit [Fintype G] in
theorem core_anti : Antitone (core R) := fun A B hAB =>
  card_le_card fun f hf => by
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact fun g hg => hf g (hAB hg)

omit [Fintype G] in
theorem core_le_pan {A : Finset G} (hA : A.Nonempty) : core R A ≤ pan R A :=
  card_le_card fun f hf => by
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    obtain ⟨g, hg⟩ := hA
    exact ⟨g, hg, hf g hg⟩

omit [Fintype G] in
@[simp]
theorem pan_empty : pan R ∅ = 0 := by
  simp [pan]

omit [Fintype G] in
@[simp]
theorem core_empty : core R ∅ = Fintype.card F := by
  simp [core]

-- Adding the genome `g` to `A` adds to the pan-genome the families of `g` absent from `A`.
theorem pan_insert [DecidableEq G] (g : G) (A : Finset G) :
    pan R (insert g A) = pan R A + #{f | R g f ∧ ∀ g' ∈ A, ¬R g' f} := by
  classical
  rw [pan, pan, ← card_union_of_disjoint]
  · congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_insert, exists_eq_or_imp]
    by_cases h : ∃ g' ∈ A, R g' f
    · simp [h]
    · simp only [h, false_or, or_false, iff_self_and]
      exact fun _ g' hg' hR => h ⟨g', hg', hR⟩
  · rw [disjoint_filter]
    rintro f - ⟨g', hg', h⟩ ⟨-, h'⟩
    exact h' g' hg' h

omit [Fintype F] in
theorem frequency_le_card (f : F) : frequency R f ≤ Fintype.card G :=
  card_filter_le _ _

omit [Fintype F] in
theorem frequency_eq_card_iff {f : F} : frequency R f = Fintype.card G ↔ ∀ g, R g f := by
  rw [frequency, ← card_univ, card_filter_eq_iff]
  simp

theorem pan_univ (hR : ∀ f, ∃ g, R g f) : pan R univ = Fintype.card F := by
  rw [pan, filter_true_of_mem fun f _ => ?_, card_univ]
  obtain ⟨g, hg⟩ := hR f
  exact ⟨g, mem_univ g, hg⟩

theorem core_univ : core R univ = #(coreFamilies R) := by
  rw [core, coreFamilies]
  congr 1
  ext f
  simp [frequency_eq_card_iff]

/-! ### The curves along an ordering -/

/-- **Shape of the pan- and core-genome curves.** Along any ordering `σ : Fin n ≃ G` of the
genomes, which lists them as `G_(i+1) = σ i`:

* the pan curve `k ↦ pan {G_1, …, G_k}` is monotone and the core curve `k ↦ core {G_1, …, G_k}`
  is antitone, as functions of `k : ℕ`, with `{G_1, …, G_k}` empty for `k = 0` and all of the
  genomes for `k ≥ n`;
* `core {G_1, …, G_k} ≤ pan {G_1, …, G_k}` for `1 ≤ k ≤ n`;
* for `k < n`, the increment of the pan curve at step `k + 1` is the number of families present
  in `G_(k+1)` and absent from `G_1, …, G_k`:
  `pan {G_1, …, G_(k+1)} = pan {G_1, …, G_k} + #{f | R G_(k+1) f ∧ ∀ i ∈ {1, …, k}, ¬R G_i f}`.

Here `R g f` means that genome `g` contains a member of family `f`, and `pan(A)` and `core(A)`
count the families present in at least one and in every genome of `A`, as in N. M. Chaudhari,
V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis pipeline*, Scientific
Reports 6 (2016), 24373, Methods, “Pan-genome profile analysis”. -/
theorem monotone_antitone_increment :
    Monotone (fun k => (sizeCurves R σ k).1) ∧ Antitone (fun k => (sizeCurves R σ k).2) ∧
      (∀ k, 1 ≤ k → k ≤ n → (sizeCurves R σ k).2 ≤ (sizeCurves R σ k).1) ∧
      ∀ k (hk : k < n), (sizeCurves R σ (k + 1)).1 =
        (sizeCurves R σ k).1 + #{f | R (σ ⟨k, hk⟩) f ∧ ∀ i : Fin n, (i : ℕ) < k → ¬R (σ i) f} := by
  refine ⟨fun a b hab => pan_mono R (firstGenomes_mono σ hab),
    fun a b hab => core_anti R (firstGenomes_mono σ hab),
    fun k h₁ hk => core_le_pan R (firstGenomes_nonempty σ h₁ hk), fun k hk => ?_⟩
  classical
  rw [fst_sizeCurves, fst_sizeCurves, firstGenomes_succ σ hk, pan_insert]
  congr 2
  refine filter_congr fun f _ => and_congr_right fun _ => ⟨fun h i hi => h _ ?_, fun h g hg => ?_⟩
  · simpa using hi
  · simpa using h (σ.symm g) (by simpa using hg)

/-- **Pan- and core-genome sizes of all the genomes.** If every gene family is present in some
genome, then along any ordering `σ : Fin n ≃ G` of the `n` genomes the pan curve takes at `k = n`
the value `Fintype.card F`, the number of families, and the core curve the number of core
families, those present in all `n` genomes; neither value depends on `σ`.

Here `R g f` means that genome `g` contains a member of family `f`, as in N. M. Chaudhari,
V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis pipeline*, Scientific
Reports 6 (2016), 24373, Methods, “Pan-genome profile analysis” and “Pan-genome sequence
extraction”. -/
theorem at_card (hR : ∀ f, ∃ g, R g f) :
    sizeCurves R σ n = (Fintype.card F, #(coreFamilies R)) :=
  Prod.ext (by rw [fst_sizeCurves, firstGenomes_of_le σ le_rfl, pan_univ R hR])
    (by rw [snd_sizeCurves, firstGenomes_of_le σ le_rfl, core_univ])

/-! ### Expected sizes of a random set of genomes -/

private theorem powersetCard_univ_filter_subset [DecidableEq G] (S : Finset G) (k : ℕ) :
    {A ∈ powersetCard k (univ : Finset G) | A ⊆ S} = powersetCard k S := by
  ext A
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  tauto

-- Summed over the `k`-element sets of genomes, each family `f` is in the core genome of
-- `C(m_f, k)` of them.
theorem sum_core_powersetCard (k : ℕ) :
    ∑ A ∈ powersetCard k univ, core R A = ∑ f, (frequency R f).choose k := by
  calc ∑ A ∈ powersetCard k univ, core R A
      = ∑ A ∈ powersetCard k univ, ∑ f, if ∀ g ∈ A, R g f then 1 else 0 := by
        simp only [core, card_filter]
    _ = ∑ f, ∑ A ∈ powersetCard k univ, if ∀ g ∈ A, R g f then 1 else 0 := sum_comm
    _ = ∑ f, #{A ∈ powersetCard k univ | ∀ g ∈ A, R g f} := by simp only [card_filter]
    _ = ∑ f, (frequency R f).choose k := by
        classical
        refine sum_congr rfl fun f _ => ?_
        rw [frequency, ← card_powersetCard, ← powersetCard_univ_filter_subset {g | R g f}]
        congr 1
        ext A
        simp [subset_iff]

-- Summed over the `k`-element sets of genomes, each family `f` is in the pan-genome of all but
-- the `C(n - m_f, k)` of them drawn from the genomes that lack it.
theorem sum_pan_powersetCard (k : ℕ) :
    ∑ A ∈ powersetCard k univ, pan R A =
      ∑ f, ((Fintype.card G).choose k - (Fintype.card G - frequency R f).choose k) := by
  calc ∑ A ∈ powersetCard k univ, pan R A
      = ∑ A ∈ powersetCard k univ, ∑ f, if ∃ g ∈ A, R g f then 1 else 0 := by
        simp only [pan, card_filter]
    _ = ∑ f, ∑ A ∈ powersetCard k univ, if ∃ g ∈ A, R g f then 1 else 0 := sum_comm
    _ = ∑ f, #{A ∈ powersetCard k univ | ∃ g ∈ A, R g f} := by simp only [card_filter]
    _ = ∑ f, ((Fintype.card G).choose k - (Fintype.card G - frequency R f).choose k) := by
        classical
        refine sum_congr rfl fun f _ => ?_
        have hsplit := card_filter_add_card_filter_not (s := powersetCard k (univ : Finset G))
          (fun A => ∃ g ∈ A, R g f)
        have hlack : #{A ∈ powersetCard k (univ : Finset G) | ¬∃ g ∈ A, R g f} =
            (Fintype.card G - frequency R f).choose k := by
          have hcard := card_filter_add_card_filter_not (s := (univ : Finset G)) (R · f)
          rw [card_univ] at hcard
          rw [show Fintype.card G - frequency R f = #{g | ¬R g f} by rw [frequency]; omega,
            ← card_powersetCard, ← powersetCard_univ_filter_subset {g | ¬R g f}]
          congr 1
          exact filter_congr fun A _ => by simp [subset_iff]
        rw [card_powersetCard, card_univ] at hsplit
        omega

theorem expect_pan {k : ℕ} (hk : k ≤ Fintype.card G) :
    𝔼 A ∈ powersetCard k univ, (pan R A : ℝ) =
      ∑ f, (1 - ((Fintype.card G - frequency R f).choose k : ℝ) / (Fintype.card G).choose k) := by
  have hC : ((Fintype.card G).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [expect_eq_sum_div_card, card_powersetCard, card_univ, ← Nat.cast_sum, sum_pan_powersetCard,
    Nat.cast_sum, sum_div]
  refine sum_congr rfl fun f _ => ?_
  rw [Nat.cast_sub (Nat.choose_le_choose k (Nat.sub_le _ _)), sub_div, div_self hC]

theorem expect_core (k : ℕ) :
    𝔼 A ∈ powersetCard k univ, (core R A : ℝ) =
      ∑ f, ((frequency R f).choose k : ℝ) / (Fintype.card G).choose k := by
  rw [expect_eq_sum_div_card, card_powersetCard, card_univ, ← Nat.cast_sum, sum_core_powersetCard,
    Nat.cast_sum, sum_div]

/-- **Expected pan- and core-genome sizes of a random set of genomes.** For `k ≤ n`, a uniformly
random `k`-element set `A` of the `n` genomes has

* `𝔼 pan(A) = ∑ f, (1 - C(n - m_f, k) / C(n, k))`: family `f` is missing from the pan-genome of
  `A` exactly when `A` is drawn from the `n - m_f` genomes that lack it;
* `𝔼 core(A) = ∑ f, C(m_f, k) / C(n, k)`: family `f` is in the core genome of `A` exactly when
  `A` is drawn from the `m_f` genomes that contain it.

Here `pan(A)` and `core(A)` count the families present in at least one and in every genome of
`A`, `m_f` is the number of genomes containing a member of family `f`, both sums run over all the
families, `C(a, k)` is the binomial coefficient, `0` for `k > a`, and the expectation is the
average over the `C(n, k)` subsets of size `k`. A family present in no genome adds `0` to both
sums when `k ≥ 1`. For `k = 0`, `A` is empty and both sides are `0` for the pan-genome and the
number of families for the core genome. The pan- and core-genome sizes are those of
N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an ultra-fast pan-genome analysis pipeline*,
Scientific Reports 6 (2016), 24373, Methods, “Pan-genome profile analysis”. -/
theorem expect_pan_core {k : ℕ} (hk : k ≤ Fintype.card G) :
    𝔼 A ∈ powersetCard k univ, (pan R A : ℝ) =
        ∑ f, (1 - ((Fintype.card G - frequency R f).choose k : ℝ) / (Fintype.card G).choose k) ∧
      𝔼 A ∈ powersetCard k univ, (core R A : ℝ) =
        ∑ f, ((frequency R f).choose k : ℝ) / (Fintype.card G).choose k :=
  ⟨expect_pan R hk, expect_core R k⟩

/-! ### The gene family frequency spectrum -/

-- A sum over the families of a function of their frequency, vanishing at `0`, is a sum over
-- the gene family frequency spectrum `(#{f | m_f = j})_{j = 1, …, n}`.
theorem sum_comp_frequency (φ : ℕ → ℝ) (hφ : φ 0 = 0) :
    ∑ f, φ (frequency R f) =
      ∑ j ∈ Icc 1 (Fintype.card G), (#{f | frequency R f = j} : ℝ) * φ j := by
  rw [← sum_fiberwise_of_maps_to (t := range (Fintype.card G + 1)) (g := frequency R)
    fun f _ => mem_range.2 (Nat.lt_succ_of_le (frequency_le_card R f))]
  have hfiber (j : ℕ) : ∑ f with frequency R f = j, φ (frequency R f) =
      (#{f | frequency R f = j} : ℝ) * φ j := by
    rw [sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul]
  simp only [hfiber]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < Fintype.card G + 1), hφ, mul_zero,
    zero_add, zero_add, Ico_add_one_right_eq_Icc]

theorem expect_pan_eq_sum_spectrum {k : ℕ} (hk : k ≤ Fintype.card G) :
    𝔼 A ∈ powersetCard k univ, (pan R A : ℝ) = ∑ j ∈ Icc 1 (Fintype.card G),
      (#{f | frequency R f = j} : ℝ) *
        (1 - ((Fintype.card G - j).choose k : ℝ) / (Fintype.card G).choose k) := by
  have hC : ((Fintype.card G).choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  rw [(expect_pan_core R hk).1]
  exact sum_comp_frequency R
    (fun j => 1 - ((Fintype.card G - j).choose k : ℝ) / (Fintype.card G).choose k)
    (by simp [div_self hC])

theorem expect_core_eq_sum_spectrum {k : ℕ} (hk₁ : 1 ≤ k) (hk : k ≤ Fintype.card G) :
    𝔼 A ∈ powersetCard k univ, (core R A : ℝ) = ∑ j ∈ Icc 1 (Fintype.card G),
      (#{f | frequency R f = j} : ℝ) * ((j.choose k : ℝ) / (Fintype.card G).choose k) := by
  rw [(expect_pan_core R hk).2]
  exact sum_comp_frequency R (fun j => (j.choose k : ℝ) / (Fintype.card G).choose k)
    (by simp [Nat.choose_eq_zero_of_lt (show 0 < k by omega)])

/-- **The expected curves depend only on the gene family frequency spectrum.** Take two
collections of genomes and gene families, with presence relations `R` and `R'`, having the same
number `n` of genomes and the same gene family frequency spectrum `(#{f | m_f = j})_{j = 1, …, n}`,
where `m_f` is the number of genomes containing a member of family `f`. Then for every `k ≥ 1`
a uniformly random `k`-element set `A` of genomes has the same expected pan-genome size
`𝔼 pan(A)` for both, and the same expected core-genome size `𝔼 core(A)`. Here `pan(A)` and
`core(A)` count the families present in at least one and in every genome of `A`, and the
expectation is the average over the subsets of size `k`; for `k > n`, where there are none, both
averages are `0`. The spectrum leaves out the families present in no genome, which add nothing
to either expectation when `k ≥ 1`.

The pan- and core-genome sizes are those of N. M. Chaudhari, V. K. Gupta and C. Dutta, *BPGA: an
ultra-fast pan-genome analysis pipeline*, Scientific Reports 6 (2016), 24373, Methods,
“Pan-genome profile analysis”. -/
theorem expect_eq_of_spectrum_eq {G' F' : Type*} [Fintype G'] [Fintype F'] (R' : G' → F' → Prop)
    [DecidableRel R'] (hn : Fintype.card G' = Fintype.card G)
    (hs : ∀ j ∈ Icc 1 (Fintype.card G), #{f | frequency R f = j} = #{f | frequency R' f = j})
    {k : ℕ} (hk : 1 ≤ k) :
    𝔼 A ∈ powersetCard k univ, (pan R A : ℝ) = 𝔼 A ∈ powersetCard k univ, (pan R' A : ℝ) ∧
      𝔼 A ∈ powersetCard k univ, (core R A : ℝ) = 𝔼 A ∈ powersetCard k univ, (core R' A : ℝ) := by
  rcases le_or_gt k (Fintype.card G) with hkn | hkn
  · rw [expect_pan_eq_sum_spectrum R hkn, expect_pan_eq_sum_spectrum R' (hn ▸ hkn),
      expect_core_eq_sum_spectrum R hk hkn, expect_core_eq_sum_spectrum R' hk (hn ▸ hkn), hn]
    exact ⟨sum_congr rfl fun j hj => by rw [hs j hj], sum_congr rfl fun j hj => by rw [hs j hj]⟩
  · have h : powersetCard k (univ : Finset G) = ∅ := powersetCard_eq_empty.2 (by rwa [card_univ])
    have h' : powersetCard k (univ : Finset G') = ∅ :=
      powersetCard_eq_empty.2 (by rwa [card_univ, hn])
    simp [h, h']

end sizeCurves

end Domains.Biology.Omics.PanGenomeCurves
