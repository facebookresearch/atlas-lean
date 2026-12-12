/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.InformationTheory.LogSum
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Brégman’s permanent bound by random-order entropy

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §8.3, pp. 161–164, Theorem 8.4 and Lemma 8.5. The book presents
Brégman’s permanent bound using Radhakrishnan’s random-order entropy proof.
-/

@[expose] public section

namespace InformationTheory

open Finset Real

/-- One reveal splits `s` into fibers. Their sizes give the conditional probabilities under the
uniform law on `s`; the entropy of the reveal is at most the log of its number of values. -/
private theorem log_card_split {α β : Type*} [DecidableEq β] (s : Finset α) (hs : s.Nonempty)
    (f : α → β) :
    (s.card : ℝ) * log s.card ≤ (s.card : ℝ) * log (s.image f).card +
      ∑ b ∈ s.image f, ((s.filter fun x ↦ f x = b).card : ℝ) *
        log (s.filter fun x ↦ f x = b).card := by
  let c (b : β) := ((s.filter fun x ↦ f x = b).card : ℝ)
  have hc : ∑ b ∈ s.image f, c b = s.card := by
    unfold c
    exact_mod_cast (card_eq_sum_card_image f s).symm
  have h := Real.sum_mul_log_sum_div_sum_le_sum_mul_log_div (s.image f) c (fun _ ↦ 1)
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ zero_lt_one)
  have hp : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hq : (0 : ℝ) < (s.image f).card := by exact_mod_cast (hs.image f).card_pos
  simp only [hc, sum_const, nsmul_eq_mul, mul_one, div_one, log_div hp.ne' hq.ne'] at h
  linarith

/-- Log-cardinality bound for a set of outcomes distinguished by finite words. `allowed x i`
may depend on `x`: it must contain the `i`th letter of every outcome agreeing with `x` on all
previous letters. The sum on the right is `s.card` times its uniform expected path cost. -/
private theorem card_mul_log_card_le_sum_log_branching {α β : Type*} {n : ℕ} (s : Finset α)
    (hs : s.Nonempty) (word : α → Fin n → β) (hinj : Set.InjOn word (s : Set α))
    (allowed : α → Fin n → Finset β)
    (hbranch : ∀ x ∈ s, ∀ y ∈ s, ∀ i, (∀ k < i, word x k = word y k) → word y i ∈ allowed x i) :
    (s.card : ℝ) * log s.card ≤ ∑ x ∈ s, ∑ i, log (allowed x i).card := by
  classical
  induction n generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := hs
    have hsing : s = {x} := by
      ext y
      simp only [mem_singleton]
      exact ⟨fun hy ↦ hinj hy hx (Subsingleton.elim _ _), fun e ↦ e ▸ hx⟩
    simp [hsing]
  | succ n ih =>
    let f (x : α) := word x 0
    let B := s.image f
    let t (b : β) := s.filter fun x ↦ f x = b
    have hsum (g : α → ℝ) : ∑ b ∈ B, ∑ x ∈ t b, g x = ∑ x ∈ s, g x :=
      sum_fiberwise_of_maps_to (fun x hx ↦ mem_image_of_mem f hx) g
    have hhead : (s.card : ℝ) * log B.card ≤ ∑ x ∈ s, log (allowed x 0).card := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx ↦ log_le_log ?_ ?_
      · exact_mod_cast (hs.image f).card_pos
      · apply Nat.cast_le.mpr <| card_le_card ?_
        intro b hb
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        exact hbranch x hx y hy 0 fun k hk ↦ (Fin.not_lt_zero k hk).elim
    have htail (b) (hb : b ∈ B) :
        ((t b).card : ℝ) * log (t b).card ≤
          ∑ x ∈ t b, ∑ i : Fin n, log (allowed x i.succ).card := by
      obtain ⟨z, hz, he⟩ := mem_image.mp hb
      have hne : (t b).Nonempty := ⟨z, mem_filter.mpr ⟨hz, he⟩⟩
      apply ih (t b) hne (fun x i ↦ word x i.succ) _ (fun x i ↦ allowed x i.succ)
      · intro x hx y hy i hprefix
        obtain ⟨hx', hx₀⟩ := mem_filter.mp hx
        obtain ⟨hy', hy₀⟩ := mem_filter.mp hy
        apply hbranch x hx' y hy' i.succ
        intro k hk
        cases k using Fin.cases with
        | zero => exact hx₀.trans hy₀.symm
        | succ k => exact hprefix k (Fin.succ_lt_succ_iff.mp hk)
      · intro x hx y hy hxy
        obtain ⟨hx', hx₀⟩ := mem_filter.mp hx
        obtain ⟨hy', hy₀⟩ := mem_filter.mp hy
        apply hinj hx' hy'
        funext k
        exact Fin.cases (hx₀.trans hy₀.symm) (congrFun hxy) k
    calc (s.card : ℝ) * log s.card ≤ (s.card : ℝ) * log B.card +
          ∑ b ∈ B, ((t b).card : ℝ) * log (t b).card := log_card_split s hs f
      _ ≤ (∑ x ∈ s, log (allowed x 0).card) +
          ∑ b ∈ B, ∑ x ∈ t b, ∑ i : Fin n, log (allowed x i.succ).card :=
        add_le_add hhead (sum_le_sum htail)
      _ = _ := by
        rw [hsum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ ↦ (Fin.sum_univ_succ (fun i ↦ log (allowed x i).card)).symm

/-- Perfect matchings supported by the given sets of allowable columns. -/
private abbrev SupportedMatching {n : ℕ} (S : Fin n → Finset (Fin n)) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, σ i ∈ S i}

/-- Fixed-order entropy bound for the uniform perfect matching, in nats. `τ i` is the row
revealed at step `i`. A column is available if it is allowed in that row and was not used in
any earlier row. The bound does not average over reveal orders. -/
private theorem log_card_supportedMatching_le {n : ℕ} (S : Fin n → Finset (Fin n))
    (τ : Equiv.Perm (Fin n))
    (hne : Nonempty (SupportedMatching S)) :
    log (Fintype.card (SupportedMatching S)) ≤ 1 / (Fintype.card (SupportedMatching S) : ℝ) *
      ∑ σ : SupportedMatching S, ∑ i,
        log ((S (τ i)).filter (fun j ↦ ∀ k < i, σ.val (τ k) ≠ j)).card := by
  classical
  let word (σ : SupportedMatching S) (i : Fin n) := σ.val (τ i)
  let allowed (σ : SupportedMatching S) (i : Fin n) :=
    (S (τ i)).filter fun j ↦ ∀ k < i, σ.val (τ k) ≠ j
  have hinj : Set.InjOn word (univ : Finset (SupportedMatching S)) := by
    intro x _ y _ hxy
    apply Subtype.ext
    apply Equiv.ext
    intro j
    obtain ⟨k, rfl⟩ := τ.surjective j
    exact congrFun hxy k
  have h := card_mul_log_card_le_sum_log_branching univ (univ_nonempty_iff.mpr hne)
    word hinj allowed (by
    intro x _ y _ i he
    refine mem_filter.mpr ⟨y.property _, fun k hk hkj ↦ hk.ne ?_⟩
    exact τ.injective (y.val.injective ((he k hk).symm.trans hkj)))
  rw [one_div_mul_eq_div, le_div_iff₀ (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)), mul_comm]
  simpa only [card_univ, allowed] using h

end InformationTheory

namespace Combinatorics

open Finset Equiv Real

variable {E : Type*} [LinearOrder E]

private def remaining (T : Finset E) (τ : Perm E) (i : E) : ℕ :=
  (T.filter fun j ↦ τ i ≤ τ j).card

/-- For a fixed ordering the remaining counts on `T` are exactly `1,…,|T|`, each once. -/
private lemma sum_remaining (T : Finset E) (τ : Perm E) (g : ℕ → ℝ) :
    ∑ j ∈ T, g (remaining T τ j) = ∑ k ∈ Ico 1 (T.card + 1), g k := by
  have hlt {i j : E} (hi : i ∈ T) (hij : τ i < τ j) : remaining T τ j < remaining T τ i := by
    apply card_lt_card
    have hsub : (T.filter fun k ↦ τ j ≤ τ k) ⊆ T.filter fun k ↦ τ i ≤ τ k := by
      intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, hij.le.trans (mem_filter.mp hk).2⟩
    apply (ssubset_iff_of_subset hsub).2
    exact ⟨i, by simp [hi], by simp [hij.not_ge]⟩
  have hinj : Set.InjOn (remaining T τ) T := by
    intro i hi j hj he
    rcases lt_trichotomy (τ i) (τ j) with h | h | h
    · exact ((hlt hi h).ne he.symm).elim
    · exact τ.injective h
    · exact ((hlt hj h).ne he).elim
  have him : T.image (remaining T τ) = Ico 1 (T.card + 1) := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      exact mem_Ico.mpr ⟨card_pos.mpr ⟨j, by simp [hj]⟩, Nat.lt_succ_of_le (card_filter_le _ _)⟩
    · simp [card_image_of_injOn hinj, Nat.card_Ico]
  rw [← him, sum_image hinj]

variable [Fintype E]

/-- Swapping the two queried elements before assigning ranks preserves the sum over orders. -/
private lemma sum_remaining_eq (T : Finset E) {i j : E} (hi : i ∈ T) (hj : j ∈ T)
    (g : ℕ → ℝ) :
    ∑ τ : Perm E, g (remaining T τ i) = ∑ τ : Perm E, g (remaining T τ j) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro τ
  congr 1
  change (T.filter fun k ↦ τ i ≤ τ k).card =
    (T.filter fun k ↦ τ ((Equiv.swap i j) j) ≤ τ ((Equiv.swap i j) k)).card
  apply card_equiv (Equiv.swap i j)
  intro k
  simp only [mem_filter, swap_apply_right, swap_apply_self]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [swap_apply_def, hki, hkj, hi, hj]

/-- **Uniform relative rank.** For a fixed element of a subset, averaging any real function
of its remaining count over all permutations gives the uniform average over `1,…,|T|`. -/
private theorem mean_perm_remaining_eq (T : Finset E) {i : E} (hi : i ∈ T) (g : ℕ → ℝ) :
    (1 / (Fintype.card (Perm E) : ℝ)) *
        ∑ τ : Perm E, g ((T.filter fun j ↦ τ i ≤ τ j).card) =
      (∑ k ∈ Ico 1 (T.card + 1), g k) / T.card := by
  have h : (T.card : ℝ) * (∑ τ : Perm E, g (remaining T τ i)) =
      Fintype.card (Perm E) * (∑ k ∈ Ico 1 (T.card + 1), g k) := by
    calc
      _ = ∑ j ∈ T, ∑ τ : Perm E, g (remaining T τ i) := by simp
      _ = ∑ j ∈ T, ∑ τ : Perm E, g (remaining T τ j) :=
        sum_congr rfl fun j hj ↦ sum_remaining_eq T hi hj g
      _ = ∑ τ : Perm E, ∑ j ∈ T, g (remaining T τ j) := sum_comm
      _ = _ := by simp only [sum_remaining, sum_const, card_univ, nsmul_eq_mul]
  have hT : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i, hi⟩).ne'
  have hP : (Fintype.card (Perm E) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  change 1 / (Fintype.card (Perm E) : ℝ) * (∑ τ : Perm E, g (remaining T τ i)) = _
  field_simp
  linarith only [h]

/-- **Random-order logarithmic factor for Brégman's bound.** In a uniformly random order of
a finite linearly ordered type, the expected log of the number of members of `T` at or after
`i ∈ T` is `log (|T|!) / |T|`. -/
private theorem mean_perm_log_remaining (T : Finset E) {i : E} (hi : i ∈ T) :
    (1 / (Fintype.card (Perm E) : ℝ)) *
        ∑ τ : Perm E, log ((T.filter fun j ↦ τ i ≤ τ j).card : ℝ) =
      log (T.card.factorial : ℝ) / T.card := by
  rw [mean_perm_remaining_eq T hi (fun k ↦ log (k : ℝ))]
  congr 1
  have hk (k : ℕ) (hk : k ∈ Ico 1 (T.card + 1)) : (k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Ico.mp hk).1)
  rw [← Real.log_prod hk, ← Nat.cast_prod, prod_Ico_id_eq_factorial]

end Combinatorics

namespace InformationTheory

open Finset Equiv Real

/-- A column is still available at the reveal of row `x` precisely when its matched row
has rank at least `ρ x`. Here `ρ` maps rows to ranks and `ρ.symm` is the reveal order. -/
private lemma card_available_eq_card_remaining {n : ℕ} (S : Fin n → Finset (Fin n))
    (σ : SupportedMatching S) (ρ : Perm (Fin n)) (x : Fin n) :
    ((S x).filter (fun j ↦ ∀ k < ρ x, σ.val (ρ.symm k) ≠ j)).card =
      (((S x).map σ.val.symm.toEmbedding).filter (fun y ↦ ρ x ≤ ρ y)).card := by
  apply card_equiv σ.val.symm
  intro j
  simp only [mem_filter, mem_map_equiv, symm_symm, apply_symm_apply]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h k hk he ↦ ?_⟩
  · by_contra! hlt
    exact h _ hlt (by simp)
  · rw [← he] at h
    exact hk.not_ge (by simpa using h)

/-- **Logarithmic Brégman bound for a support family.** When at least one perfect matching
uses an allowed column in every row, the logarithm of the number of such matchings is at
most the sum over rows of `log (r!) / r`, where `r` is the number of allowed columns. -/
private theorem log_card_supportedMatching_le_sum_log_factorial_div {n : ℕ}
    (S : Fin n → Finset (Fin n)) (hne : Nonempty (SupportedMatching S)) :
    log (Fintype.card (SupportedMatching S)) ≤
      ∑ x, log ((S x).card.factorial : ℝ) / (S x).card := by
  classical
  let M : ℝ := Fintype.card (SupportedMatching S)
  let P : ℝ := Fintype.card (Perm (Fin n))
  let T (σ : SupportedMatching S) (x : Fin n) := (S x).map σ.val.symm.toEmbedding
  let cost (ρ : Perm (Fin n)) (σ : SupportedMatching S) (x : Fin n) :=
    log (((T σ x).filter fun y ↦ ρ x ≤ ρ y).card : ℝ)
  let B (x : Fin n) := log ((S x).card.factorial : ℝ) / (S x).card
  have hM : 0 < M := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hP : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  have hrow (σ : SupportedMatching S) (x : Fin n) : ∑ ρ, cost ρ σ x = P * B x := by
    have hx : x ∈ T σ x := mem_map_equiv.mpr (σ.property x)
    have h := Combinatorics.mean_perm_log_remaining (T σ x) hx
    rw [one_div_mul_eq_div] at h
    simpa only [P, B, T, card_map, mul_comm] using (div_eq_iff hP.ne').mp h
  have hfix (ρ : Perm (Fin n)) : M * log M ≤ ∑ σ, ∑ x, cost ρ σ x := by
    have h := log_card_supportedMatching_le S ρ.symm hne
    rw [one_div_mul_eq_div, le_div_iff₀ hM] at h
    rw [mul_comm]
    refine h.trans_eq (sum_congr rfl fun σ _ ↦ ?_)
    let f (k : Fin n) := log (((S (ρ.symm k)).filter
      fun j ↦ ∀ l < k, σ.val (ρ.symm l) ≠ j).card : ℝ)
    calc
      ∑ k, f k = ∑ x, f (ρ x) := (Equiv.sum_comp ρ f).symm
      _ = _ := by simp only [f, symm_apply_apply, card_available_eq_card_remaining, cost, T]
  have hsum : ∑ ρ, ∑ σ, ∑ x, cost ρ σ x = P * M * ∑ x, B x := by
    rw [sum_comm]
    calc
      _ = ∑ _σ : SupportedMatching S, ∑ x, P * B x := by
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [sum_comm]; simp only [hrow]
      _ = _ := by simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul, M]; ring
  have h := sum_le_sum (s := univ) fun ρ _ ↦ hfix ρ
  rw [hsum, sum_const, card_univ, nsmul_eq_mul] at h
  change P * (M * log M) ≤ P * M * ∑ x, B x at h
  rw [← mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (mul_pos hP hM)).mp h

end InformationTheory

namespace InformationTheory
open Finset Real

private lemma permanent_eq_card_matching {n : ℕ} (S : Fin n → Finset (Fin n)) :
    (Matrix.of fun i j ↦ if j ∈ S i then (1 : ℕ) else 0).permanent =
      Fintype.card (SupportedMatching S) := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Fintype.prod_boole]
  rw [Fintype.card_subtype, card_filter]
  apply sum_congr rfl; intro σ _
  split_ifs with h <;> simp_all
/-- **Brégman's permanent bound.** For a square zero-one matrix $A$, let $r_i$ be the sum of
its $i$th row. Then $\operatorname{perm}(A)\le\prod_i(r_i!)^{1/r_i}$, where a factor with
$r_i=0$ is read as $1$ (the exponent $1/0$ is taken to be $0$).

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §8.3, Theorem 8.4, pp. 162–164. The source sets aside the
zero-permanent case; the value 1 for a zero-row factor is the convention used here. -/
theorem permanent_le_prod_factorial_rpow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    let r (i : Fin n) := ∑ j, A i j
    (A.permanent : ℝ) ≤ ∏ i, (Nat.factorial (r i) : ℝ) ^ ((r i : ℝ)⁻¹) := by
  classical
  intro r
  let S (i : Fin n) := univ.filter fun j ↦ A i j = 1
  have he (i j : Fin n) : (if j ∈ S i then (1 : ℕ) else 0) = A i j := by
    rcases hA i j with h | h <;> simp [S, h]
  have hr (i : Fin n) : (S i).card = r i := by
    dsimp only [S]
    rw [card_filter]
    exact sum_congr rfl fun j _ ↦ by simpa [S] using he i j
  have hmat : (Matrix.of fun i j ↦ if j ∈ S i then (1 : ℕ) else 0) = A := by ext; apply he
  have hp := permanent_eq_card_matching S
  rw [hmat] at hp
  rw [hp]
  by_cases hne : Nonempty (SupportedMatching S)
  · have h := log_card_supportedMatching_le_sum_log_factorial_div S hne
    simp_rw [hr] at h
    have hl := Real.exp_le_exp.mpr h
    rw [Real.exp_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)), Real.exp_sum] at hl
    exact hl.trans_eq (prod_congr rfl fun i _ ↦ by
      rw [rpow_def_of_pos (by positivity), div_eq_mul_inv])
  · have : IsEmpty (SupportedMatching S) := not_nonempty_iff.mp hne
    rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity

end InformationTheory
