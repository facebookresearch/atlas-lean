/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Möbius inversion for biochemical epistasis coefficients

For `L` mutations, a genotype is the subset `s` of mutations it carries, and a phenotype `y(s)`
is a real number for each of the `2^L` genotypes. The biochemical (local) epistasis model of
order `K` writes `y(s)` as the sum of coefficients `β_c` over the subsets `c ⊆ s` with
`|c| ≤ K` (that is `interactionValue L K β s`). At full order `K = L` every `y` is fit
exactly, with unique coefficients given by Möbius inversion over the subset lattice; a
truncated model of order `K` is exact if and only if the Möbius coefficients of order greater
than `K` vanish. The proof evaluates the alternating inner sums over the subset lattice by
reindexing along `c ↦ c \ b`, swaps the double sums over nested subsets, and computes the
four-element powerset for the pairwise case.

## Main results

* `WantedExt.Biology.BiochemicalEpistasisMobiusWanted.epistasisCoefficients`: the
  Möbius-inversion coefficients `β_c = ∑_{b ⊆ c} (-1)^{|c|-|b|} y(b)`.
* `WantedExt.Biology.BiochemicalEpistasisMobiusWanted.biochemicalEpistasis_mobiusInversion`:
  full-order fit, uniqueness of the coefficients, the pairwise formula, and the truncation
  criterion.

Source: A. Moulana, T. Dupic, A. M. Phillips et al., "Compensatory epistasis maintains ACE2
affinity in SARS-CoV-2 Omicron BA.1", Nature Communications 13 (2022), Methods "Epistasis
analysis", Eqs. (8)–(9), https://doi.org/10.1038/s41467-022-34506-z.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.BiochemicalEpistasisMobiusWanted

open Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis

/-- The Möbius-inversion epistasis coefficients of a phenotype `y` on `L` mutations: for each set
`c` of mutations, `β_c = ∑_{b ⊆ c} (-1)^{|c| - |b|} y(b)`, the sum over the powerset of `c`. -/
noncomputable def epistasisCoefficients (L : ℕ) (y : Variant L → ℝ) (c : Variant L) : ℝ :=
  ∑ b ∈ c.powerset, (-1 : ℝ) ^ (c.card - b.card) * y b

private theorem sum_powerset_neg_one_pow_card_real {α : Type*} [DecidableEq α]
    (x : Finset α) :
    (∑ m ∈ x.powerset, (-1 : ℝ) ^ m.card) = (if x = ∅ then 1 else 0) := by
  have hcast : (∑ m ∈ x.powerset, (-1 : ℝ) ^ m.card)
      = (((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ)) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro m _
    push_cast
    ring
  rw [hcast, Finset.sum_powerset_neg_one_pow_card]
  by_cases hx : x = ∅ <;> simp [hx]

private theorem sum_filter_subset_pow {α : Type*} [DecidableEq α] {b s : Finset α}
    (hbs : b ⊆ s) :
    (∑ c ∈ s.powerset.filter (fun c => b ⊆ c), (-1 : ℝ) ^ (c.card - b.card))
      = ∑ t ∈ (s \ b).powerset, (-1 : ℝ) ^ t.card := by
  apply Finset.sum_bij (fun c _ => c \ b)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_powerset] at hc
    rw [Finset.mem_powerset]
    intro x hxc
    rw [Finset.mem_sdiff] at hxc ⊢
    exact ⟨hc.1 hxc.1, hxc.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, Finset.mem_powerset] at hc₁ hc₂
    have e1 : b ∪ (c₁ \ b) = c₁ := Finset.union_sdiff_of_subset hc₁.2
    have e2 : b ∪ (c₂ \ b) = c₂ := Finset.union_sdiff_of_subset hc₂.2
    rw [← e1, ← e2, heq]
  · intro t ht
    simp only [Finset.mem_powerset] at ht
    refine ⟨b ∪ t, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with hxb | hxt
        · exact hbs hxb
        · exact (Finset.mem_sdiff.mp (ht hxt)).1
      · exact Finset.subset_union_left
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxb | hxt, hnb⟩
        · exact absurd hxb hnb
        · exact hxt
      · intro hxt
        refine ⟨Or.inr hxt, ?_⟩
        intro hxb
        exact (Finset.mem_sdiff.mp (ht hxt)).2 hxb
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_powerset] at hc
    rw [Finset.card_sdiff_of_subset hc.2]

private theorem inner_sum_subset_pow {α : Type*} [DecidableEq α] {b s : Finset α}
    (hbs : b ⊆ s) :
    (∑ c ∈ s.powerset.filter (fun c => b ⊆ c), (-1 : ℝ) ^ (c.card - b.card))
      = (if b = s then 1 else 0) := by
  rw [sum_filter_subset_pow hbs, sum_powerset_neg_one_pow_card_real]
  by_cases h : b = s
  · subst h
    simp
  · have hne : s \ b ≠ ∅ := by
      intro he
      apply h
      ext x
      exact ⟨fun hxb => hbs hxb, fun hxs => Finset.sdiff_eq_empty_iff_subset.mp he hxs⟩
    simp [hne, h]

private theorem neg_one_pow_sub_of_le {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) :
    (-1 : ℝ) ^ (k₃ - k₂) = (-1 : ℝ) ^ (k₃ - k₁) * (-1 : ℝ) ^ (k₂ - k₁) := by
  have hadd : (k₃ - k₂) + (k₂ - k₁) = k₃ - k₁ := by omega
  have hsq : (-1 : ℝ) ^ (k₂ - k₁) * (-1 : ℝ) ^ (k₂ - k₁) = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : (-1 : ℝ) ^ (k₃ - k₁)
      = (-1 : ℝ) ^ (k₃ - k₂) * (-1 : ℝ) ^ (k₂ - k₁) := by
    rw [← hadd, pow_add]
  rw [h2, mul_assoc, hsq, mul_one]

private theorem inner_sum_subset_pow' {α : Type*} [DecidableEq α] {d c : Finset α}
    (hdc : d ⊆ c) :
    (∑ b ∈ c.powerset.filter (fun b => d ⊆ b), (-1 : ℝ) ^ (c.card - b.card))
      = (if d = c then 1 else 0) := by
  have hexp : ∀ b ∈ c.powerset.filter (fun b => d ⊆ b),
      (-1 : ℝ) ^ (c.card - b.card)
        = (-1 : ℝ) ^ (c.card - d.card) * (-1 : ℝ) ^ (b.card - d.card) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_powerset] at hb
    exact neg_one_pow_sub_of_le (Finset.card_le_card hb.2) (Finset.card_le_card hb.1)
  have hsum : (∑ b ∈ c.powerset.filter (fun b => d ⊆ b), (-1 : ℝ) ^ (c.card - b.card))
      = (-1 : ℝ) ^ (c.card - d.card)
        * (∑ b ∈ c.powerset.filter (fun b => d ⊆ b), (-1 : ℝ) ^ (b.card - d.card)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hexp
  rw [hsum, inner_sum_subset_pow hdc]
  by_cases h : d = c
  · subst h
    simp
  · simp [h]

private theorem sum_powerset_swap {α : Type*} [DecidableEq α] (s : Finset α)
    (F : Finset α → Finset α → ℝ) :
    (∑ c ∈ s.powerset, ∑ b ∈ c.powerset, F b c)
      = ∑ b ∈ s.powerset, ∑ c ∈ s.powerset.filter (fun c => b ⊆ c), F b c := by
  have h1 : ∀ c ∈ s.powerset, (∑ b ∈ c.powerset, F b c)
      = ∑ b ∈ s.powerset, (if b ⊆ c then F b c else 0) := by
    intro c hc
    have heq : s.powerset.filter (fun b => b ⊆ c) = c.powerset := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨Finset.Subset.trans h (Finset.mem_powerset.mp hc), h⟩
    rw [← heq, Finset.sum_filter]
  calc (∑ c ∈ s.powerset, ∑ b ∈ c.powerset, F b c)
      = ∑ c ∈ s.powerset, ∑ b ∈ s.powerset, (if b ⊆ c then F b c else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ b ∈ s.powerset, ∑ c ∈ s.powerset, (if b ⊆ c then F b c else 0) :=
        Finset.sum_comm
    _ = ∑ b ∈ s.powerset, ∑ c ∈ s.powerset.filter (fun c => b ⊆ c), F b c := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_filter]

private theorem sum_powerset_swap_filter {α : Type*} [DecidableEq α] (c : Finset α)
    (K : ℕ) (H : Finset α → Finset α → ℝ) :
    (∑ b ∈ c.powerset, ∑ S ∈ b.powerset.filter (fun S => S.card ≤ K), H S b)
      = ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K),
          ∑ b ∈ c.powerset.filter (fun b => S ⊆ b), H S b := by
  have h1 : ∀ b ∈ c.powerset, (∑ S ∈ b.powerset.filter (fun S => S.card ≤ K), H S b)
      = ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K), (if S ⊆ b then H S b else 0) := by
    intro b hb
    have heq : (c.powerset.filter (fun S => S.card ≤ K)).filter (fun S => S ⊆ b)
        = b.powerset.filter (fun S => S.card ≤ K) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro h
        exact ⟨h.2, h.1.2⟩
      · intro h
        exact ⟨⟨Finset.Subset.trans h.1 (Finset.mem_powerset.mp hb), h.2⟩, h.1⟩
    rw [← heq, Finset.sum_filter]
  calc (∑ b ∈ c.powerset, ∑ S ∈ b.powerset.filter (fun S => S.card ≤ K), H S b)
      = ∑ b ∈ c.powerset, ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K),
          (if S ⊆ b then H S b else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K),
          ∑ b ∈ c.powerset, (if S ⊆ b then H S b else 0) :=
        Finset.sum_comm
    _ = ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K),
          ∑ b ∈ c.powerset.filter (fun b => S ⊆ b), H S b := by
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_filter]

private theorem powerset_filter_card_le_full (L : ℕ) (s : Variant L) :
    s.powerset.filter (fun S => S.card ≤ L) = s.powerset := by
  apply Finset.filter_true_of_mem
  intro S hS
  exact le_trans (Finset.card_le_card (Finset.mem_powerset.mp hS))
    (card_finset_fin_le s)

private theorem interactionValue_full (L : ℕ) (β : Variant L → ℝ) (s : Variant L) :
    interactionValue L L β s = ∑ S ∈ s.powerset, β S := by
  simp only [interactionValue, powerset_filter_card_le_full]

private theorem sum_powerset_ite_self {α : Type*} [DecidableEq α] (s : Finset α)
    (g : Finset α → ℝ) :
    (∑ b ∈ s.powerset, (if b = s then (1 : ℝ) else 0) * g b) = g s := by
  have h : ∀ b ∈ s.powerset, ((if b = s then (1 : ℝ) else 0) * g b)
      = (if b = s then g b else 0) := by
    intro b _
    by_cases hb : b = s <;> simp [hb]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp [Finset.mem_powerset]

/-- **Möbius inversion for biochemical epistasis coefficients** (Moulana et al. 2022, Eqs. (8)–(9)).
Let `L` be the number of mutations and `y : Variant L → ℝ` any phenotype on the `2^L` genotypes
(`Variant L = Finset (Fin L)`, subsets of an `L`-element type, the page's `[L] = {1, …, L}` up to
indexing). With `epistasisCoefficients L y` the Möbius coefficients above and `interactionValue`
the order-`n` sum `∑_{S ⊆ s, |S| ≤ n} β_S` (which includes the empty set, so it is the page's
`β_∅ + ∑_{c ⊆ s, 1 ≤ |c| ≤ K} β_c`):

1. (full-order fit) every `y` is fit exactly at order `L` by its Möbius coefficients;
2. (uniqueness) those coefficients are the unique exact coefficients at order `L`;
3. (pairwise) for distinct `i, j`, `β_{i,j} = y({i,j}) - y({i}) - y({j}) + y(∅)`;
4. (truncation) for `K ≤ L`, some coefficients fit `y` exactly at order `K` iff the Möbius
   coefficients of order greater than `K` vanish (the page states `K < L`; at `K = L` both sides
   hold, the condition being vacuous).

Source: A. Moulana, T. Dupic, A. M. Phillips et al., "Compensatory epistasis maintains ACE2
affinity in SARS-CoV-2 Omicron BA.1", Nature Communications 13 (2022), Methods "Epistasis
analysis", Eqs. (8)–(9), https://doi.org/10.1038/s41467-022-34506-z. -/
public theorem biochemicalEpistasis_mobiusInversion (L : ℕ) (y : Variant L → ℝ) :
  (∀ s, y s = interactionValue L L (epistasisCoefficients L y) s) ∧
  (∀ β : Variant L → ℝ, (∀ s, y s = interactionValue L L β s) → β = epistasisCoefficients L y) ∧
  (∀ i j : Fin L, i ≠ j →
    epistasisCoefficients L y {i, j} = y {i, j} - y {i} - y {j} + y ∅) ∧
  (∀ K : ℕ, K ≤ L →
    ((∃ β : Variant L → ℝ, ∀ s, y s = interactionValue L K β s) ↔
      ∀ c : Variant L, K < c.card → epistasisCoefficients L y c = 0)) := by
  have hexpand : ∀ c : Variant L, epistasisCoefficients L y c
      = ∑ b ∈ c.powerset, (-1 : ℝ) ^ (c.card - b.card) * y b := fun c => rfl
  have hfit : ∀ s : Variant L, y s = interactionValue L L (epistasisCoefficients L y) s := by
    intro s
    rw [interactionValue_full]
    calc y s = ∑ b ∈ s.powerset, (if b = s then (1 : ℝ) else 0) * y b :=
          (sum_powerset_ite_self s y).symm
      _ = ∑ b ∈ s.powerset, ∑ c ∈ s.powerset.filter (fun c => b ⊆ c),
            (-1 : ℝ) ^ (c.card - b.card) * y b := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [← Finset.sum_mul, inner_sum_subset_pow (Finset.mem_powerset.mp hb)]
      _ = ∑ c ∈ s.powerset, ∑ b ∈ c.powerset, (-1 : ℝ) ^ (c.card - b.card) * y b :=
          (sum_powerset_swap s _).symm
      _ = ∑ S ∈ s.powerset, epistasisCoefficients L y S :=
          Finset.sum_congr rfl (fun c _ => (hexpand c).symm)
  refine ⟨hfit, ?uniq, ?pair, ?trunc⟩
  · intro β hβ
    funext c
    have hy : ∀ s : Variant L, y s = ∑ S ∈ s.powerset, β S := by
      intro s
      rw [hβ s, interactionValue_full]
    rw [hexpand c]
    calc β c = ∑ d ∈ c.powerset, (if d = c then (1 : ℝ) else 0) * β d :=
          (sum_powerset_ite_self c β).symm
      _ = ∑ d ∈ c.powerset, ∑ b ∈ c.powerset.filter (fun b => d ⊆ b),
            (-1 : ℝ) ^ (c.card - b.card) * β d := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_mul, inner_sum_subset_pow' (Finset.mem_powerset.mp hd)]
      _ = ∑ b ∈ c.powerset, ∑ d ∈ b.powerset, (-1 : ℝ) ^ (c.card - b.card) * β d :=
          (sum_powerset_swap c _).symm
      _ = ∑ b ∈ c.powerset, (-1 : ℝ) ^ (c.card - b.card) * y b := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hy b, Finset.mul_sum]
  · intro i j hij
    have hpow : ({i, j} : Finset (Fin L)).powerset
        = ({∅, {i}, {j}, {i, j}} : Finset (Finset (Fin L))) := by
      ext b
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        by_cases hi : i ∈ b <;> by_cases hj : j ∈ b
        · right; right; right
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hxb
            simpa only [Finset.mem_insert, Finset.mem_singleton] using h hxb
          · intro hx
            rcases hx with hxi | hxj
            · rw [hxi]
              exact hi
            · rw [hxj]
              exact hj
        · right; left
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hxb
            have hx := h hxb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxi | hxj
            · exact hxi
            · exfalso
              apply hj
              rw [← hxj]
              exact hxb
          · intro hx
            rw [hx]
            exact hi
        · right; right; left
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hxb
            have hx := h hxb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxi | hxj
            · exfalso
              apply hi
              rw [← hxi]
              exact hxb
            · exact hxj
          · intro hx
            rw [hx]
            exact hj
        · left
          ext x
          constructor
          · intro hxb
            have hx := h hxb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxi | hxj
            · exfalso
              apply hi
              rw [← hxi]
              exact hxb
            · exfalso
              apply hj
              rw [← hxj]
              exact hxb
          · intro hne
            exact absurd hne (Finset.notMem_empty x)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Finset.empty_subset _
        · intro x hx
          simp only [Finset.mem_singleton] at hx
          simp [hx]
        · intro x hx
          simp only [Finset.mem_singleton] at hx
          simp [hx]
        · exact fun _ hx => hx
    have hmem : i ∉ ({j} : Finset (Fin L)) := fun h => hij (Finset.mem_singleton.mp h)
    have hcard2 : ({i, j} : Finset (Fin L)).card = 2 := by
      rw [Finset.card_insert_of_notMem hmem, Finset.card_singleton]
    have h1 : (∅ : Finset (Fin L))
        ∉ ({{i}, {j}, {i, j}} : Finset (Finset (Fin L))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hmem' := Finset.mem_singleton_self i
        rw [← h] at hmem'
        exact Finset.notMem_empty i hmem'
      · intro h
        have hmem' := Finset.mem_singleton_self j
        rw [← h] at hmem'
        exact Finset.notMem_empty j hmem'
      · intro h
        have hmem' : i ∈ ({i, j} : Finset (Fin L)) := Finset.mem_insert_self i {j}
        rw [← h] at hmem'
        exact Finset.notMem_empty i hmem'
    have h2 : ({i} : Finset (Fin L)) ∉ ({{j}, {i, j}} : Finset (Finset (Fin L))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · intro h
        exact hij (Finset.singleton_inj.mp h)
      · intro h
        have hjmem : j ∈ ({i, j} : Finset (Fin L)) :=
          Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        rw [← h] at hjmem
        rw [Finset.mem_singleton] at hjmem
        exact hij hjmem.symm
    have h3 : ({j} : Finset (Fin L)) ∉ ({{i, j}} : Finset (Finset (Fin L))) := by
      simp only [Finset.mem_singleton]
      intro h
      have himem : i ∈ ({i, j} : Finset (Fin L)) := Finset.mem_insert_self i {j}
      rw [← h] at himem
      rw [Finset.mem_singleton] at himem
      exact hij himem
    rw [hexpand {i, j}, hpow, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_singleton]
    simp only [hcard2, Finset.card_singleton, Finset.card_empty,
      show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      show (2 : ℕ) - 2 = 0 from rfl]
    ring
  · intro K _
    constructor
    · rintro ⟨β, hβ⟩ c hc
      rw [hexpand c]
      have hyRfl : ∀ b : Variant L, interactionValue L K β b
          = ∑ S ∈ b.powerset.filter (fun S => S.card ≤ K), β S := fun b => rfl
      have hy : ∀ b : Variant L, y b
          = ∑ S ∈ b.powerset.filter (fun S => S.card ≤ K), β S := by
        intro b
        rw [hβ b]
        exact hyRfl b
      calc (∑ b ∈ c.powerset, (-1 : ℝ) ^ (c.card - b.card) * y b)
          = ∑ b ∈ c.powerset, ∑ S ∈ b.powerset.filter (fun S => S.card ≤ K),
              (-1 : ℝ) ^ (c.card - b.card) * β S := by
            apply Finset.sum_congr rfl
            intro b _
            rw [hy b, Finset.mul_sum]
        _ = ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K),
              ∑ b ∈ c.powerset.filter (fun b => S ⊆ b),
                (-1 : ℝ) ^ (c.card - b.card) * β S :=
            sum_powerset_swap_filter c K _
        _ = ∑ S ∈ c.powerset.filter (fun S => S.card ≤ K), 0 := by
            apply Finset.sum_congr rfl
            intro S hS
            simp only [Finset.mem_filter, Finset.mem_powerset] at hS
            have hle := hS.2
            have hne : S ≠ c := by
              intro heq
              subst heq
              omega
            rw [← Finset.sum_mul, inner_sum_subset_pow' hS.1]
            simp [hne]
        _ = 0 := Finset.sum_const_zero
    · intro hvan
      refine ⟨epistasisCoefficients L y, fun s => ?_⟩
      have hfull : y s = ∑ S ∈ s.powerset, epistasisCoefficients L y S := by
        rw [hfit s, interactionValue_full]
      have hsub : s.powerset.filter (fun S => S.card ≤ K) ⊆ s.powerset :=
        Finset.filter_subset _ _
      have hvan0 : ∀ S ∈ s.powerset, S ∉ s.powerset.filter (fun S => S.card ≤ K) →
          epistasisCoefficients L y S = 0 := by
        intro S hmem hnin
        simp only [Finset.mem_filter, not_and] at hnin
        have hlt : K < S.card := by
          have hle : ¬ S.card ≤ K := hnin hmem
          omega
        exact hvan S hlt
      have hsum := Finset.sum_subset hsub hvan0
      simp only [interactionValue]
      rw [hfull]
      exact hsum.symm

end WantedExt.Biology.BiochemicalEpistasisMobiusWanted
