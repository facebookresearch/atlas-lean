/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Universal sum encodings of bounded multisets

This file states the sum-based injective multiset encodings behind Lemma 5 and
Corollary 6 of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. Each encoding is an idealized update function `f` whose
multiset sum `M ↦ (M.map f).sum` is injective on multisets of size below a bound
`N`, hence universal: every multiset function `g` factors through the sum. The
GIN form adds the `(1 + ε)` self-weight with `ε` irrational.

## Main results

- `countable_wlColor`: if `C` is countable then `WLColor C k` is countable at
  every round `k`.
- `countable_range_of_bounded_multiset`: if `X` is countable then
  `g '' {M : Multiset X | M.card < N}` is countable for every `N` and `g`.
- `exists_rat_sum_injOn_bounded_multiset`: if `X` is countable then some
  `f : X → ℚ` is injective with `(M.map f).sum` injective on `{M | M.card < N}`.
- `exists_sum_universal_bounded_multiset`: if `X` is countable then some
  `f : X → ℝ` has `(M.map f).sum` injective on `{M | M.card < N}` and every
  `g : Multiset X → β` factors through that sum there.
- `exists_vec_sum_universal_bounded_multiset`: if `X` is countable and `n ≠ 0`
  then some `f : X → Fin n → ℝ` has `(M.map f).sum` injective on
  `{M | M.card < N}` and every `g : Multiset X → β` factors through that sum.
- `exists_gin_sum_universal_bounded_multiset`: if `X` is countable then some
  `f : X → ℝ` makes `(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on
  `{p | p.2.card < N}` for every irrational `ε`, and every `g` into a nonempty
  `β` factors through that GIN update there.
- `exists_gin_vec_sum_universal_bounded_multiset`: if `X` is countable and
  `n ≠ 0` then some `f : X → Fin n → ℝ` makes
  `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on `{p | p.2.card < N}` for
  every irrational `ε`, and every `g` into a nonempty `β` factors through it.
-/

@[expose] public section

set_option autoImplicit false

namespace CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing

universe u v

private theorem split_zero {E : Multiset ℕ} :
    E = Multiset.replicate (Multiset.count 0 E) 0 +
      Multiset.filter (fun k => k ≠ 0) E := by
  have h := Multiset.filter_add_not (fun k : ℕ => k = 0) E
  have h0 : Multiset.filter (fun k : ℕ => k = 0) E =
      Multiset.replicate (Multiset.count 0 E) 0 :=
    Multiset.filter_eq' E 0
  have h1 : Multiset.filter (fun k : ℕ => ¬ k = 0) E =
      Multiset.filter (fun k => k ≠ 0) E := rfl
  rw [h0, h1] at h
  exact h.symm

private theorem sum_replicate_zero {b c : ℕ} :
    ((Multiset.replicate c 0).map (fun k => b ^ k)).sum = c := by
  have h1 : Multiset.map (fun k : ℕ => b ^ k) (Multiset.replicate c 0) =
      Multiset.replicate c 1 := by
    rw [Multiset.map_replicate]
    simp
  rw [h1, Multiset.sum_replicate]
  simp

private theorem sum_filter_ne {b : ℕ} {R : Multiset ℕ}
    (hR : ∀ k ∈ R, k ≠ 0) :
    (R.map (fun k => b ^ k)).sum =
      b * ((R.map (fun k => k - 1)).map (fun k => b ^ k)).sum := by
  have hpow : ∀ k ∈ R, b ^ k = b * b ^ (k - 1) := by
    intro k hk
    have hk0 : k ≠ 0 := hR k hk
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have h2 : k = (k - 1) + 1 := (Nat.sub_add_cancel h1).symm
    conv_lhs => rw [h2, pow_succ]
    exact mul_comm _ _
  have hmap : R.map (fun k : ℕ => b ^ k) =
      R.map (fun k => b * b ^ (k - 1)) :=
    Multiset.map_congr rfl (fun k hk => hpow k hk)
  have hmap3 : Multiset.map (fun k : ℕ => b ^ (k - 1)) R =
      Multiset.map (fun k => b ^ k) (R.map (fun k => k - 1)) :=
    (Multiset.map_map _ _ _).symm
  rw [hmap, Multiset.sum_map_mul_left, hmap3]

private theorem sum_split {b : ℕ} {E : Multiset ℕ} :
    (E.map (fun k => b ^ k)).sum = Multiset.count 0 E +
      b * (((Multiset.filter (fun k => k ≠ 0) E).map
        (fun k => k - 1)).map (fun k => b ^ k)).sum := by
  have hE : E.map (fun k : ℕ => b ^ k) =
      (Multiset.replicate (Multiset.count 0 E) 0).map (fun k => b ^ k) +
        (Multiset.filter (fun k => k ≠ 0) E).map (fun k => b ^ k) := by
    conv_lhs => rw [@split_zero E, Multiset.map_add]
  rw [hE, Multiset.sum_add, sum_replicate_zero]
  have hR : ∀ k ∈ Multiset.filter (fun k : ℕ => k ≠ 0) E, k ≠ 0 := by
    intro k hk
    exact (Multiset.mem_filter.mp hk).2
  rw [sum_filter_ne hR]

private theorem shift_roundtrip {R : Multiset ℕ}
    (hR : ∀ k ∈ R, k ≠ 0) :
    (R.map (fun k => k - 1)).map (fun k => k + 1) = R := by
  have h : R.map (fun k : ℕ => (k - 1) + 1) = R := by
    have hmap : R.map (fun k : ℕ => (k - 1) + 1) = R.map id := by
      apply Multiset.map_congr rfl
      intro k hk
      have hk0 : k ≠ 0 := hR k hk
      have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      exact Nat.sub_add_cancel h1
    rw [hmap]
    simp
  have hmm : (R.map (fun k : ℕ => k - 1)).map (fun k => k + 1) =
      R.map (fun k : ℕ => (k - 1) + 1) := Multiset.map_map _ _ _
  rw [hmm, h]

private theorem eq_zero_of_powSum_zero {b : ℕ} (hb : 0 < b)
    {E : Multiset ℕ}
    (h : (E.map (fun k => b ^ k)).sum = 0) : E = 0 := by
  by_contra hne
  have hcard : 0 < E.card := by
    have hne0 : E.card ≠ 0 := by
      intro hc0
      exact hne (Multiset.card_eq_zero.mp hc0)
    exact Nat.pos_of_ne_zero hne0
  have hle : ∀ x ∈ E.map (fun k : ℕ => b ^ k), 1 ≤ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.one_le_pow k b hb
  have hsum : E.card • (1 : ℕ) ≤ (E.map (fun k => b ^ k)).sum := by
    have hcard_eq : E.card = (E.map (fun k : ℕ => b ^ k)).card := by
      rw [Multiset.card_map]
    rw [hcard_eq]
    exact Multiset.card_nsmul_le_sum hle
  rw [h, nsmul_one, Nat.cast_id] at hsum
  omega

private theorem powSum_inj_aux {b : ℕ} (hb : 2 ≤ b) :
    ∀ (n : ℕ) (E1 E2 : Multiset ℕ),
      (E1.map (fun k => b ^ k)).sum = n →
      (E2.map (fun k => b ^ k)).sum = n →
      E1.card < b → E2.card < b → E1 = E2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E1 E2 h1 h2 hc1 hc2
    have hbpos : 0 < b := by omega
    have hS1 : (E1.map (fun k : ℕ => b ^ k)).sum = Multiset.count 0 E1 +
        b * ((((Multiset.filter (fun k => k ≠ 0) E1).map
          (fun k => k - 1)).map (fun k => b ^ k)).sum) := sum_split
    have hS2 : (E2.map (fun k : ℕ => b ^ k)).sum = Multiset.count 0 E2 +
        b * ((((Multiset.filter (fun k => k ≠ 0) E2).map
          (fun k => k - 1)).map (fun k => b ^ k)).sum) := sum_split
    have hc1lt : Multiset.count 0 E1 < b :=
      lt_of_le_of_lt (Multiset.count_le_card 0 E1) hc1
    have hc2lt : Multiset.count 0 E2 < b :=
      lt_of_le_of_lt (Multiset.count_le_card 0 E2) hc2
    have hmod : Multiset.count 0 E1 = Multiset.count 0 E2 := by
      have e1 : n % b = (Multiset.count 0 E1) % b := by
        rw [← h1, hS1, Nat.add_mul_mod_self_left]
      have e2 : n % b = (Multiset.count 0 E2) % b := by
        rw [← h2, hS2, Nat.add_mul_mod_self_left]
      rw [Nat.mod_eq_of_lt hc1lt] at e1
      rw [Nat.mod_eq_of_lt hc2lt] at e2
      omega
    by_cases hn : n = 0
    · subst hn
      have z1 : E1 = 0 := eq_zero_of_powSum_zero hbpos h1
      have z2 : E2 = 0 := eq_zero_of_powSum_zero hbpos h2
      rw [z1, z2]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hTw : ((((Multiset.filter (fun k => k ≠ 0) E1).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) =
          ((((Multiset.filter (fun k => k ≠ 0) E2).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) := by
        have heq : Multiset.count 0 E1 + b *
            ((((Multiset.filter (fun k => k ≠ 0) E1).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) =
            Multiset.count 0 E2 + b *
            ((((Multiset.filter (fun k => k ≠ 0) E2).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) := by
          rw [← hS1, ← hS2, h1, h2]
        rw [hmod] at heq
        have hmul : b *
            ((((Multiset.filter (fun k => k ≠ 0) E1).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) =
            b * ((((Multiset.filter (fun k => k ≠ 0) E2).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) :=
          add_left_cancel heq
        exact Nat.mul_left_cancel hbpos hmul
      have hTlt : ((((Multiset.filter (fun k => k ≠ 0) E1).map
          (fun k => k - 1)).map (fun k => b ^ k)).sum) < n := by
        by_cases hT0 : ((((Multiset.filter (fun k => k ≠ 0) E1).map
            (fun k => k - 1)).map (fun k => b ^ k)).sum) = 0
        · rw [hT0] at ⊢
          omega
        · have hTpos : 0 < ((((Multiset.filter (fun k => k ≠ 0) E1).map
              (fun k => k - 1)).map (fun k => b ^ k)).sum) :=
            Nat.pos_of_ne_zero hT0
          have h2le : 2 *
              ((((Multiset.filter (fun k => k ≠ 0) E1).map
              (fun k => k - 1)).map (fun k => b ^ k)).sum) ≤ b *
              ((((Multiset.filter (fun k => k ≠ 0) E1).map
              (fun k => k - 1)).map (fun k => b ^ k)).sum) :=
            Nat.mul_le_mul_right _ hb
          omega
      have hFcard1 : ((Multiset.filter (fun k : ℕ => k ≠ 0) E1).map
          (fun k => k - 1)).card < b := by
        have hle : ((Multiset.filter (fun k : ℕ => k ≠ 0) E1).map
            (fun k => k - 1)).card ≤ E1.card := by
          calc ((Multiset.filter (fun k : ℕ => k ≠ 0) E1).map
                (fun k => k - 1)).card
              = (Multiset.filter (fun k => k ≠ 0) E1).card :=
                Multiset.card_map _ _
            _ ≤ E1.card := Multiset.card_le_card (Multiset.filter_le _ _)
        exact lt_of_le_of_lt hle hc1
      have hFcard2 : ((Multiset.filter (fun k : ℕ => k ≠ 0) E2).map
          (fun k => k - 1)).card < b := by
        have hle : ((Multiset.filter (fun k : ℕ => k ≠ 0) E2).map
            (fun k => k - 1)).card ≤ E2.card := by
          calc ((Multiset.filter (fun k : ℕ => k ≠ 0) E2).map
                (fun k => k - 1)).card
              = (Multiset.filter (fun k => k ≠ 0) E2).card :=
                Multiset.card_map _ _
            _ ≤ E2.card := Multiset.card_le_card (Multiset.filter_le _ _)
        exact lt_of_le_of_lt hle hc2
      have hF : (Multiset.filter (fun k : ℕ => k ≠ 0) E1).map
          (fun k => k - 1) =
          (Multiset.filter (fun k : ℕ => k ≠ 0) E2).map
          (fun k => k - 1) :=
        ih _ hTlt _ _ rfl hTw.symm hFcard1 hFcard2
      have hRmem1 : ∀ k ∈ Multiset.filter (fun k : ℕ => k ≠ 0) E1,
          k ≠ 0 := by
        intro k hk
        exact (Multiset.mem_filter.mp hk).2
      have hRmem2 : ∀ k ∈ Multiset.filter (fun k : ℕ => k ≠ 0) E2,
          k ≠ 0 := by
        intro k hk
        exact (Multiset.mem_filter.mp hk).2
      have hR : Multiset.filter (fun k : ℕ => k ≠ 0) E1 =
          Multiset.filter (fun k : ℕ => k ≠ 0) E2 := by
        have e1 := shift_roundtrip
          (R := Multiset.filter (fun k : ℕ => k ≠ 0) E1) hRmem1
        have e2 := shift_roundtrip
          (R := Multiset.filter (fun k : ℕ => k ≠ 0) E2) hRmem2
        have hmap : ((Multiset.filter (fun k : ℕ => k ≠ 0) E1).map
            (fun k => k - 1)).map (fun k => k + 1) =
            ((Multiset.filter (fun k : ℕ => k ≠ 0) E2).map
            (fun k => k - 1)).map (fun k => k + 1) := by
          rw [hF]
        rw [e1, e2] at hmap
        exact hmap
      have s1 := @split_zero E1
      have s2 := @split_zero E2
      rw [hmod, hR] at s1
      exact s1.trans s2.symm

private theorem exists_factor_of_injOn {α γ β : Type*}
    [Inhabited α] (s : α → γ) (S : Set α) (hs : Set.InjOn s S)
    (g : α → β) :
    ∃ φ : γ → β, ∀ x ∈ S, g x = φ (s x) := by
  classical
  refine ⟨fun y => if h : ∃ x ∈ S, s x = y then g h.choose else g default,
    fun x hx => ?_⟩
  have hex : ∃ x' ∈ S, s x' = s x := ⟨x, hx, rfl⟩
  simp only
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨hmem, hseq⟩ := hspec
  have heq : Classical.choose hex = x := hs hmem hx hseq
  simp only [heq]

private theorem exists_factor_of_injOn_nonempty {α γ β : Type*}
    [Nonempty β] (s : α → γ) (S : Set α) (hs : Set.InjOn s S)
    (g : α → β) :
    ∃ φ : γ → β, ∀ x ∈ S, g x = φ (s x) := by
  classical
  have : Inhabited β := Classical.inhabited_of_nonempty inferInstance
  refine ⟨fun y => if h : ∃ x ∈ S, s x = y then g h.choose else default,
    fun x hx => ?_⟩
  have hex : ∃ x' ∈ S, s x' = s x := ⟨x, hx, rfl⟩
  simp only
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨hmem, hseq⟩ := hspec
  have heq : Classical.choose hex = x := hs hmem hx hseq
  simp only [heq]

private theorem ratSum_cast {X : Type*} (f : X → ℚ) (M : Multiset X) :
    (M.map (fun x => (f x : ℝ))).sum = (((M.map f).sum : ℚ) : ℝ) := by
  have hmm : M.map (fun x : X => (f x : ℝ)) =
      (M.map f).map Rat.cast := by
    rw [Multiset.map_map]
    rfl
  rw [hmm, ← Rat.cast_multiset_sum]

private theorem vec_sum_apply {X : Type*} {n : ℕ} (fs : X → ℝ)
    (fv : X → Fin n → ℝ) (M : Multiset X) (i : Fin n)
    (h : ∀ x, fv x i = fs x) :
    ((M.map fv).sum) i = (M.map fs).sum := by
  have hev : ∀ v : Fin n → ℝ, (Pi.evalAddMonoidHom (fun _ => ℝ) i) v = v i :=
    fun v => rfl
  have hsum := AddMonoidHom.map_multiset_sum
    (Pi.evalAddMonoidHom (fun _ => ℝ) i) (M.map fv)
  simp only [hev] at hsum
  rw [hsum]
  have hmm : (M.map fv).map (fun v : Fin n → ℝ => v i) = M.map fs := by
    have h1 : (M.map fv).map (fun v : Fin n → ℝ => v i) =
        M.map (fun x => fv x i) := Multiset.map_map _ _ _
    rw [h1]
    apply Multiset.map_congr rfl
    intro x _
    exact h x
  rw [hmm]

/-- If `C` is countable then so are the exact 1-WL colors at every round `k`:
`Countable C → Countable (WLColor C k)`. Colors are as in Xu, Hu, Leskovec and
Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem countable_wlColor {C : Type u} [Countable C] (k : ℕ) :
    Countable (WLColor C k) := by
  induction k with
  | zero =>
    change Countable C
    infer_instance
  | succ k ih =>
    have : Countable (WLColor C k) := ih
    change Countable (WLColor C k × Multiset (WLColor C k))
    infer_instance

/-- If `X` is countable then the range of any `g : Multiset X → Y` on multisets
of size below `N` is countable: `Set.Countable (g '' {M | M.card < N})`.
A counting fact for the multiset encodings of Xu, Hu, Leskovec and Jegelka,
*How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem countable_range_of_bounded_multiset {X : Type u} {Y : Type v} [Countable X]
    (N : ℕ) (g : Multiset X → Y) :
    Set.Countable (g '' {M : Multiset X | M.card < N}) := by
  apply Set.Countable.image _ g
  apply Set.Countable.mono (Set.subset_univ _)
  exact Set.countable_univ

/-- If `X` is countable then some idealized update function `f : X → ℚ` is
injective and its multiset sum `M ↦ (M.map f).sum` is injective on
`{M | M.card < N}`. The rational encoding of Xu, Hu, Leskovec and Jegelka,
*How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_rat_sum_injOn_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℚ,
      Function.Injective f ∧
      Set.InjOn (fun M : Multiset X => (M.map f).sum) {M | M.card < N} := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (α := X)
  set b : ℕ := max N 2 with hbdef
  have hb : 2 ≤ b := by rw [hbdef]; exact le_max_right N 2
  have hNb : N ≤ b := by rw [hbdef]; exact le_max_left N 2
  refine ⟨fun x => ((b ^ e x : ℕ) : ℚ), ?_, ?_⟩
  · apply Function.Injective.comp Nat.cast_injective
    apply Function.Injective.comp _ he
    exact Nat.pow_right_injective hb
  · intro M1 hM1 M2 hM2 heq
    have hm1 : M1.card < N := hM1
    have hm2 : M2.card < N := hM2
    have hc1 : M1.card < b := lt_of_lt_of_le hm1 hNb
    have hc2 : M2.card < b := lt_of_lt_of_le hm2 hNb
    have hE1 : (M1.map e).card < b := by
      rw [Multiset.card_map]; exact hc1
    have hE2 : (M2.map e).card < b := by
      rw [Multiset.card_map]; exact hc2
    have hcast1 : (M1.map (fun x : X => ((b ^ e x : ℕ) : ℚ))).sum =
        (((M1.map (fun x : X => b ^ e x)).sum : ℕ) : ℚ) := by
      have hmm : M1.map (fun x : X => ((b ^ e x : ℕ) : ℚ)) =
          (M1.map (fun x : X => b ^ e x)).map Nat.cast := by
        rw [Multiset.map_map]
        rfl
      rw [hmm, ← Nat.cast_multiset_sum]
    have hcast2 : (M2.map (fun x : X => ((b ^ e x : ℕ) : ℚ))).sum =
        (((M2.map (fun x : X => b ^ e x)).sum : ℕ) : ℚ) := by
      have hmm : M2.map (fun x : X => ((b ^ e x : ℕ) : ℚ)) =
          (M2.map (fun x : X => b ^ e x)).map Nat.cast := by
        rw [Multiset.map_map]
        rfl
      rw [hmm, ← Nat.cast_multiset_sum]
    simp only at heq
    rw [hcast1, hcast2] at heq
    have hnat : (M1.map (fun x : X => b ^ e x)).sum =
        (M2.map (fun x : X => b ^ e x)).sum :=
      Nat.cast_injective heq
    have hmap1 : M1.map (fun x : X => b ^ e x) =
        (M1.map e).map (fun k => b ^ k) := (Multiset.map_map _ _ _).symm
    have hmap2 : M2.map (fun x : X => b ^ e x) =
        (M2.map e).map (fun k => b ^ k) := (Multiset.map_map _ _ _).symm
    rw [hmap1, hmap2] at hnat
    have hE : M1.map e = M2.map e :=
      powSum_inj_aux hb _ _ _ hnat rfl hE1 hE2
    exact Multiset.map_injective he hE

/-- If `X` is countable then some idealized update function `f : X → ℝ` has an
injective multiset sum `M ↦ (M.map f).sum` on `{M | M.card < N}`, and every
`g : Multiset X → β` factors as `g M = φ (M.map f).sum` there. The universal sum
encoding of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural
Networks?*, ICLR 2019. -/
theorem exists_sum_universal_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℝ,
      Set.InjOn (fun M : Multiset X => (M.map f).sum) {M | M.card < N} ∧
      ∀ {β : Type v} (g : Multiset X → β),
        ∃ φ : ℝ → β, ∀ M : Multiset X, M.card < N → g M = φ (M.map f).sum := by
  obtain ⟨fq, _, hfinjOn⟩ :=
    exists_rat_sum_injOn_bounded_multiset (X := X) N
  have hs : Set.InjOn (fun M : Multiset X =>
      (M.map (fun x => (fq x : ℝ))).sum) {M | M.card < N} := by
    intro M1 hM1 M2 hM2 heq
    simp only at heq
    rw [ratSum_cast fq M1, ratSum_cast fq M2] at heq
    have hq : (M1.map fq).sum = (M2.map fq).sum :=
      Rat.cast_injective heq
    have heq2 : (fun M : Multiset X => (M.map fq).sum) M1 =
        (fun M : Multiset X => (M.map fq).sum) M2 := by
      simp only
      exact hq
    exact hfinjOn hM1 hM2 heq2
  refine ⟨_, hs, ?_⟩
  intro β g
  obtain ⟨φ, hφ⟩ := exists_factor_of_injOn _ _ hs g
  exact ⟨φ, fun M hm => hφ M hm⟩

/-- If `X` is countable and `n ≠ 0` (`[NeZero n]`) then some idealized update
function `f : X → Fin n → ℝ` has an injective multiset sum on
`{M | M.card < N}`, and every `g : Multiset X → β` factors as
`g M = φ (M.map f).sum` there. The vector universal sum encoding of Xu, Hu,
Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_vec_sum_universal_bounded_multiset {X : Type u} [Countable X]
    (N n : ℕ) [NeZero n] :
    ∃ f : X → Fin n → ℝ,
      Set.InjOn (fun M : Multiset X => (M.map f).sum) {M | M.card < N} ∧
      ∀ {β : Type v} (g : Multiset X → β),
        ∃ φ : (Fin n → ℝ) → β, ∀ M : Multiset X, M.card < N → g M = φ (M.map f).sum := by
  obtain ⟨fs, hsInj, hsUniv⟩ :=
    exists_sum_universal_bounded_multiset (X := X) (N := N)
  have hi0 : 0 < n := NeZero.pos n
  set i0 : Fin n := ⟨0, hi0⟩
  have hs : Set.InjOn (fun M : Multiset X =>
      (M.map (fun x : X => fun _ : Fin n => fs x)).sum)
      {M | M.card < N} := by
    intro M1 hM1 M2 hM2 heq
    simp only at heq
    have heq0 : ((M1.map
        (fun x : X => fun _ : Fin n => fs x)).sum) i0 =
        ((M2.map (fun x : X => fun _ : Fin n => fs x)).sum) i0 :=
      congrArg (fun v => v i0) heq
    rw [vec_sum_apply fs _ M1 i0 (fun x => rfl),
      vec_sum_apply fs _ M2 i0 (fun x => rfl)] at heq0
    have heq2 : (fun M : Multiset X => (M.map fs).sum) M1 =
        (fun M : Multiset X => (M.map fs).sum) M2 := by
      simp only
      exact heq0
    exact hsInj hM1 hM2 heq2
  refine ⟨_, hs, ?_⟩
  intro β g
  obtain ⟨φs, hφs⟩ := hsUniv g
  refine ⟨fun v => φs (v i0), fun M hm => ?_⟩
  simp only
  rw [vec_sum_apply fs _ M i0 (fun x => rfl)]
  exact hφs M hm

/-- If `X` is countable then some idealized update function `f : X → ℝ` makes,
for every irrational `ε` (`Irrational ε`), the GIN update
`(c, M) ↦ (1 + ε) * f c + (M.map f).sum` injective on `{p | p.2.card < N}`,
and every `g : X → Multiset X → β` with `β` nonempty factor as
`g c M = φ ((1 + ε) * f c + (M.map f).sum)` there. The GIN form of Xu, Hu,
Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*, ICLR 2019. -/
theorem exists_gin_sum_universal_bounded_multiset {X : Type u} [Countable X] (N : ℕ) :
    ∃ f : X → ℝ,
      ∀ ε : ℝ, Irrational ε →
        Set.InjOn
          (fun p : X × Multiset X => (1 + ε) * f p.1 + (p.2.map f).sum)
          {p | p.2.card < N} ∧
        ∀ {β : Type v} [Nonempty β] (g : X → Multiset X → β),
          ∃ φ : ℝ → β, ∀ c : X, ∀ M : Multiset X, M.card < N →
            g c M = φ ((1 + ε) * f c + (M.map f).sum) := by
  obtain ⟨fq, hfinj, hfinjOn⟩ :=
    exists_rat_sum_injOn_bounded_multiset (X := X) N
  have hsInj : Set.InjOn (fun M : Multiset X =>
      (M.map (fun x => (fq x : ℝ))).sum) {M | M.card < N} := by
    intro M1 hM1 M2 hM2 heq
    simp only at heq
    rw [ratSum_cast fq M1, ratSum_cast fq M2] at heq
    have hq : (M1.map fq).sum = (M2.map fq).sum :=
      Rat.cast_injective heq
    have heq2 : (fun M : Multiset X => (M.map fq).sum) M1 =
        (fun M : Multiset X => (M.map fq).sum) M2 := by
      simp only
      exact hq
    exact hfinjOn hM1 hM2 heq2
  have hfrinj : Function.Injective (fun x : X => (fq x : ℝ)) :=
    Function.Injective.comp Rat.cast_injective hfinj
  refine ⟨fun x => (fq x : ℝ), fun ε hε => ?_⟩
  have hgin : Set.InjOn (fun p : X × Multiset X =>
      (1 + ε) * (fq p.1 : ℝ) +
        ((p.2.map (fun x => (fq x : ℝ))).sum))
      {p | p.2.card < N} := by
    intro p1 hp1 p2 hp2 heq
    rcases p1 with ⟨c1, M1⟩
    rcases p2 with ⟨c2, M2⟩
    have hm1 : M1.card < N := hp1
    have hm2 : M2.card < N := hp2
    simp only at heq
    by_cases h : c1 = c2
    · subst h
      have hS : (M1.map (fun x : X => (fq x : ℝ))).sum =
          (M2.map (fun x : X => (fq x : ℝ))).sum :=
        add_left_cancel_iff.mp heq
      have hm1m : M1 ∈ {M : Multiset X | M.card < N} := hm1
      have hm2m : M2 ∈ {M : Multiset X | M.card < N} := hm2
      have heq2 : (fun M : Multiset X =>
          (M.map (fun x => (fq x : ℝ))).sum) M1 =
          (fun M : Multiset X =>
          (M.map (fun x => (fq x : ℝ))).sum) M2 := by
        simp only
        exact hS
      have hM : M1 = M2 := hsInj hm1m hm2m heq2
      rw [hM]
    · have hne : (fq c1 : ℝ) ≠ (fq c2 : ℝ) := fun he => h (hfrinj he)
      have hd0 : (fq c1 : ℝ) - (fq c2 : ℝ) ≠ 0 := sub_ne_zero.mpr hne
      have halg : ε * ((fq c1 : ℝ) - (fq c2 : ℝ)) =
          ((M2.map (fun x : X => (fq x : ℝ))).sum -
            (M1.map (fun x : X => (fq x : ℝ))).sum) +
            ((fq c2 : ℝ) - (fq c1 : ℝ)) := by
        linear_combination heq
      have hS1 : (M1.map (fun x : X => (fq x : ℝ))).sum =
          ((((M1.map fq).sum : ℚ)) : ℝ) := ratSum_cast fq M1
      have hS2 : (M2.map (fun x : X => (fq x : ℝ))).sum =
          ((((M2.map fq).sum : ℚ)) : ℝ) := ratSum_cast fq M2
      have hd : (fq c1 : ℝ) - (fq c2 : ℝ) =
          (((fq c1 - fq c2 : ℚ)) : ℝ) := by
        rw [Rat.cast_sub]
      have hr : ((M2.map (fun x : X => (fq x : ℝ))).sum -
          (M1.map (fun x : X => (fq x : ℝ))).sum) +
          ((fq c2 : ℝ) - (fq c1 : ℝ)) =
          (((((M2.map fq).sum - (M1.map fq).sum) +
            (fq c2 - fq c1) : ℚ)) : ℝ) := by
        rw [hS1, hS2, Rat.cast_add, Rat.cast_sub, Rat.cast_sub]
      have hdiv : ε =
          (((M2.map (fun x : X => (fq x : ℝ))).sum -
            (M1.map (fun x : X => (fq x : ℝ))).sum) +
            ((fq c2 : ℝ) - (fq c1 : ℝ))) /
            ((fq c1 : ℝ) - (fq c2 : ℝ)) :=
        (eq_div_iff hd0).mpr halg
      rw [hr, hd, ← Rat.cast_div] at hdiv
      exact False.elim (hε.ne_rat _ hdiv)
  refine ⟨hgin, ?_⟩
  intro β _ g
  obtain ⟨φ, hφ⟩ := exists_factor_of_injOn_nonempty
    (fun p : X × Multiset X => (1 + ε) * (fq p.1 : ℝ) +
      ((p.2.map (fun x => (fq x : ℝ))).sum))
    {p | p.2.card < N} hgin (fun p => g p.1 p.2)
  exact ⟨φ, fun c M hm => hφ (c, M) hm⟩

/-- If `X` is countable and `n ≠ 0` (`[NeZero n]`) then some idealized update
function `f : X → Fin n → ℝ` makes, for every irrational `ε`, the vector GIN
update `(c, M) ↦ (1 + ε) • f c + (M.map f).sum` injective on
`{p | p.2.card < N}`, and every `g : X → Multiset X → β` with `β` nonempty
factor as `g c M = φ ((1 + ε) • f c + (M.map f).sum)` there. The vector GIN form
of Xu, Hu, Leskovec and Jegelka, *How Powerful are Graph Neural Networks?*,
ICLR 2019. -/
theorem exists_gin_vec_sum_universal_bounded_multiset {X : Type u} [Countable X]
    (N n : ℕ) [NeZero n] :
    ∃ f : X → Fin n → ℝ,
      ∀ ε : ℝ, Irrational ε →
        Set.InjOn
          (fun p : X × Multiset X => (1 + ε) • f p.1 + (p.2.map f).sum)
          {p | p.2.card < N} ∧
        ∀ {β : Type v} [Nonempty β] (g : X → Multiset X → β),
          ∃ φ : (Fin n → ℝ) → β, ∀ c : X, ∀ M : Multiset X, M.card < N →
            g c M = φ ((1 + ε) • f c + (M.map f).sum) := by
  obtain ⟨fs, hgin_all⟩ :=
    exists_gin_sum_universal_bounded_multiset (X := X) (N := N)
  have hi0 : 0 < n := NeZero.pos n
  set i0 : Fin n := ⟨0, hi0⟩
  refine ⟨fun (x : X) (_ : Fin n) => fs x, fun ε hε => ?_⟩
  obtain ⟨hginInj, hginUniv⟩ := hgin_all ε hε
  have happ : ∀ (c : X) (M : Multiset X),
      (((1 + ε) • ((fun x : X => fun _ : Fin n => fs x) c) +
        ((M.map (fun x : X => fun _ : Fin n => fs x)).sum)) i0) =
        (1 + ε) * fs c + ((M.map fs).sum) := by
    intro c M
    have hfv : ((fun x : X => fun _ : Fin n => fs x) c) i0 = fs c := rfl
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfv,
      vec_sum_apply fs (fun x : X => fun _ : Fin n => fs x) M i0
        (fun x => rfl)]
  have hvec : Set.InjOn (fun p : X × Multiset X =>
      (1 + ε) • ((fun x : X => fun _ : Fin n => fs x) p.1) +
        ((p.2.map (fun x : X => fun _ : Fin n => fs x)).sum))
      {p | p.2.card < N} := by
    intro p1 hp1 p2 hp2 heq
    simp only at heq
    have heq0 : ((((1 + ε) •
        ((fun x : X => fun _ : Fin n => fs x) p1.1) +
        ((p1.2.map
          (fun x : X => fun _ : Fin n => fs x)).sum)) : Fin n → ℝ) i0) =
        ((((1 + ε) • ((fun x : X => fun _ : Fin n => fs x) p2.1) +
        ((p2.2.map (fun x : X => fun _ : Fin n => fs x)).sum)) :
          Fin n → ℝ) i0) :=
      congrArg (fun v => v i0) heq
    rw [happ p1.1 p1.2, happ p2.1 p2.2] at heq0
    have heq2 : (fun p : X × Multiset X =>
        (1 + ε) * fs p.1 + ((p.2.map fs).sum)) p1 =
        (fun p : X × Multiset X =>
        (1 + ε) * fs p.1 + ((p.2.map fs).sum)) p2 := by
      simp only
      exact heq0
    exact hginInj hp1 hp2 heq2
  refine ⟨hvec, ?_⟩
  intro β _ g
  obtain ⟨φs, hφs⟩ := hginUniv g
  refine ⟨fun v => φs (v i0), fun c M hm => ?_⟩
  simp only
  rw [happ c M]
  exact hφs c M hm

end CSLibExt.MachineLearning.NeuralNetworks.GraphMessagePassing
