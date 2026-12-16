/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.DDCFixationChain
public import Mathlib.Order.Interval.Finset.Nat

import MathlibExt.Probability.MarkovChain.AbsorptionPath
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Resolution probabilities for the DDC fixation chain

Until resolution, all losses have occurred on one copy. We count the permissible next
mutations according to whether they continue that run, preserve both copies, or leave only
one functional copy. The one-step Markov property then gives the first-resolution law.

## References

* [A. Force et al., *Preservation of duplicate genes by complementary, degenerative mutations*
  (The probability of subfunctionalization, pp. 1534–1535, (1)–(4))][force1999preservation].
* [M. Lynch and A. Force, *The probability of duplicate gene preservation by subfunctionalization*
  (p. 462; Two subfunctions, (2)–(3), pp. 463–464; Additional subfunctions, (4)–(6),
  pp. 464–466, Fig. 6)][lynch2000probability].
-/

namespace WantedExt.Biology.DDCSubfunctionalizationProbabilityWanted

open WantedExt.Biology.DDCFixationChainWanted
open MeasureTheory
open scoped BigOperators

@[expose] public section

/-- The real number `(z * μ_r / (μ_c + z * μ_r)) * ∏ j ∈ Finset.range (i - 1),
(z - j - 1) * μ_r / (μ_c + 2 * (z - j - 1) * μ_r)` for natural numbers `z` and `i`
and reals `μ_r` and `μ_c`, where `i - 1` and `z - j - 1` are truncated subtractions
of natural numbers, so that the product is empty for `i ≤ 1`, and a division by zero
gives zero. For `z ≥ 2`, `2 ≤ i ≤ z` and positive rates it is the `P_{S,i}` of the
sources.

Sources: A. Force et al., "Preservation of duplicate genes by complementary,
degenerative mutations", Genetics 151 (1999), 1531–1545,
https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability
of duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473,
https://doi.org/10.1093/genetics/154.1.459. -/
noncomputable def pathProbability (z : ℕ) (μ_r μ_c : ℝ) (i : ℕ) : ℝ :=
  ((z : ℝ) * μ_r / (μ_c + (z : ℝ) * μ_r)) *
    ∏ j ∈ Finset.range (i - 1),
      (((z - j - 1 : ℕ) : ℝ) * μ_r /
        (μ_c + 2 * ((z - j - 1 : ℕ) : ℝ) * μ_r))

/-- The real number $\sum_{i=2}^{z} \operatorname{pathProbability}(z, \mu_r, \mu_c, i)$ for a
natural number `z` and reals `μ_r` and `μ_c`, the sum of `pathProbability` over $2 \le i \le z$.
For $z \ge 2$ and positive rates it is the $P_S$ of the sources.

Sources: A. Force et al., "Preservation of duplicate genes by complementary,
degenerative mutations", Genetics 151 (1999), 1531–1545,
https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability
of duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473,
https://doi.org/10.1093/genetics/154.1.459. -/
noncomputable def totalProbability (z : ℕ) (μ_r μ_c : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 z, pathProbability z μ_r μ_c i

/-- The event that the fixation chain is first resolved, by subfunctionalization, at
the `i`-th fixation: the decoded states before `i` are unresolved and the decoded
state at `i` is subfunctionalized. -/
def resolvedBySubAt (z M : ℕ) (encode : State z ≃ Fin (M + 1)) (i : ℕ) :
    Set (ℕ → Fin (M + 1)) :=
  {ω | (∀ k < i, ¬Resolved (encode.symm (ω k))) ∧
    Subfunctionalized (encode.symm (ω i))}

/-- The event that the fixation chain is resolved by subfunctionalization: some decoded
state is subfunctionalized. -/
def resolvedBySub (z M : ℕ) (encode : State z ≃ Fin (M + 1)) :
    Set (ℕ → Fin (M + 1)) :=
  {ω | ∃ n, Subfunctionalized (encode.symm (ω n))}

/-- The event that the fixation chain is resolved by nonfunctionalization: some decoded
state is nonfunctionalized. -/
def resolvedByNon (z M : ℕ) (encode : State z ≃ Fin (M + 1)) :
    Set (ℕ → Fin (M + 1)) :=
  {ω | ∃ n, Nonfunctionalized (encode.symm (ω n))}

end

-- The shared indices still have both copies. At every other index only `c` remains.
private def trunk {z : ℕ} (c : Copy) (A : Finset (Fin z)) : State z := fun j =>
  if j ∈ A then ⟨Finset.univ, Finset.univ_nonempty⟩ else ⟨{c}, Finset.singleton_nonempty c⟩

private lemma other_ne (c : Copy) : c.rev ≠ c := (by decide : ∀ a : Fin 2, a.rev ≠ a) c

private lemma erase_copy (c : Copy) : Finset.univ.erase c = {c.rev} :=
  (by decide : ∀ a : Fin 2, Finset.univ.erase a = {a.rev}) c

private lemma univ_ne_one (c : Copy) : Finset.univ ≠ {c} :=
  (by decide : ∀ a : Fin 2, Finset.univ ≠ {a}) c

private lemma copy_cases (c d : Copy) : d = c ∨ d = c.rev :=
  (by decide : ∀ a b : Fin 2, b = a ∨ b = a.rev) c d

private lemma sole_trunk {z : ℕ} (c d : Copy) (A : Finset (Fin z)) (j : Fin z) :
    SoleCarrier (trunk c A) d j ↔ j ∉ A ∧ c = d := by
  by_cases h : j ∈ A <;> simp [SoleCarrier, trunk, h, univ_ne_one]

private lemma not_sub_trunk {z : ℕ} (c : Copy) (A : Finset (Fin z)) :
    ¬Subfunctionalized (trunk c A) := by
  intro h
  obtain ⟨j, hj⟩ := h c.rev
  exact other_ne c ((sole_trunk _ _ _ _).1 hj).2.symm

private lemma unresolved_trunk {z : ℕ} (c : Copy) {A : Finset (Fin z)} (hA : A.Nonempty) :
    ¬Resolved (trunk c A) := by
  refine fun h => h.elim (fun ⟨d, hd⟩ => ?_) (not_sub_trunk c A)
  obtain ⟨j, hj⟩ := hA
  exact hd j (by simp [trunk, hj])

private lemma nonfunctionalized_empty_trunk {z : ℕ} (c : Copy) :
    Nonfunctionalized (trunk c (∅ : Finset (Fin z))) :=
  ⟨c.rev, fun j => by simp [trunk, other_ne]⟩

private lemma not_sub_of_non {z : ℕ} {s : State z} (hn : Nonfunctionalized s) :
    ¬Subfunctionalized s := by
  obtain ⟨c, hc⟩ := hn
  intro h
  obtain ⟨j, hj⟩ := h c
  exact hc j (hj.symm ▸ Finset.mem_singleton_self c)

private lemma permitted_loss {z : ℕ} (c d : Copy) {A : Finset (Fin z)} (hA : A.Nonempty)
    (j : Fin z) : Permitted (trunk c A) (.inl (j, d)) ↔ j ∈ A := by
  by_cases h : j ∈ A <;> simp [Permitted, unresolved_trunk c hA, sole_trunk, trunk, h, eq_comm]

private lemma permitted_null {z : ℕ} (c d : Copy) {A : Finset (Fin z)} (hA : A.Nonempty) :
    Permitted (trunk c A) (.inr d) ↔ A = Finset.univ ∨ d ≠ c := by
  simp only [Permitted, unresolved_trunk c hA, not_false_eq_true, true_and, sole_trunk]
  by_cases h : c = d <;> simp [h, Ne.symm, Finset.eq_univ_iff_forall] at *

-- Permitted events leave a carrier at every index, hence define a unique destination state.
private def afterEvent {z : ℕ} (s : State z) (e : Mutation z)
    (h : ∀ j, (mutationResult s e j).Nonempty) : State z := fun j => ⟨_, h j⟩

private noncomputable def rowMass {z : ℕ} (r b : ℝ) (s : State z) (B : State z → Prop) : ℝ := by
  classical exact ∑ t ∈ Finset.univ.filter B, transitionProbability r b s t

open Classical in
private lemma rowMass_unresolved {z : ℕ} (r b : ℝ) {s : State z} (hs : ¬Resolved s)
    (hp : ∀ e : Mutation z, Permitted s e → ∀ j, (mutationResult s e j).Nonempty)
    (B : State z → Prop) : rowMass r b s B = (∑ e : Mutation z,
      if h : Permitted s e then (if B (afterEvent s e (hp e h)) then mutationRate r b e else 0)
      else 0) / totalRate r b s := by
  classical
  simp only [rowMass, transitionProbability, ite_eq_right hs, ← Finset.sum_div, destinationRate]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : Permitted s e
  · let t := afterEvent s e (hp e h)
    have heq (u : State z) : (∀ j, mutationResult s e j = (u j).val) ↔ t = u :=
      ⟨fun H => funext fun j => Subtype.ext (H j), fun H => H ▸ fun _ => rfl⟩
    simp [h, heq, t]
  · simp [h]

private def loss {z : ℕ} (c : Copy) (A : Finset (Fin z)) (j : Fin z) (d : Copy) : State z :=
  Function.update (trunk c A) j ⟨{d.rev}, Finset.singleton_nonempty _⟩

private lemma after_loss {z : ℕ} {c d : Copy} {A : Finset (Fin z)} {j : Fin z} (hj : j ∈ A)
    (h : ∀ k, (mutationResult (trunk c A) (.inl (j, d)) k).Nonempty) :
    afterEvent (trunk c A) (.inl (j, d)) h = loss c A j d := by
  funext k
  apply Subtype.ext
  by_cases hk : k = j <;> simp [afterEvent, mutationResult, loss, Function.update, hk, trunk, hj,
    erase_copy]

private lemma after_null {z : ℕ} {c d : Copy} {A : Finset (Fin z)} (hd : A = Finset.univ ∨ d ≠ c)
    (h : ∀ k, (mutationResult (trunk c A) (.inr d) k).Nonempty) :
    afterEvent (trunk c A) (.inr d) h = trunk d.rev ∅ := by
  funext k
  apply Subtype.ext
  by_cases hk : k ∈ A
  · simp [afterEvent, mutationResult, trunk, hk, erase_copy]
  · have hn : d ≠ c := hd.resolve_left fun he => hk (he ▸ Finset.mem_univ _)
    have he := (copy_cases d c).resolve_left hn.symm
    simp [afterEvent, mutationResult, trunk, hk, he, (other_ne d).symm]

private lemma sum_copies (c : Copy) (x y : ℝ) :
    (∑ d : Copy, if d = c then x else y) = x + y := by
  fin_cases c <;> simp [Fin.sum_univ_two, add_comm]

private lemma total_trunk {z : ℕ} (r b : ℝ) (c : Copy) {A : Finset (Fin z)} (hA : A.Nonempty) :
    totalRate r b (trunk c A) = A.card * (r + r) + (if A = Finset.univ then b + b else b) := by
  classical
  simp only [totalRate, Fintype.sum_sum_type, Fintype.sum_prod_type, permitted_loss c _ hA,
    permitted_null c _ hA, mutationRate]
  simp_rw [Fin.sum_univ_two]
  by_cases h : A = Finset.univ <;> fin_cases c <;>
    simp [h, ← ite_add_zero, Finset.sum_ite_mem, nsmul_eq_mul, mul_add]

-- Sum just the losses at shared indices. An observable can distinguish the two copies, but
-- within each copy the value is the same for every remaining shared index.
open Classical in
private lemma count_losses {z : ℕ} (r b : ℝ) (c : Copy) {A : Finset (Fin z)} (hA : A.Nonempty)
    (hp : ∀ e : Mutation z, Permitted (trunk c A) e →
      ∀ j, (mutationResult (trunk c A) e j).Nonempty)
    (B : State z → Prop) (x y : ℝ) (hn : ∀ d, ¬B (trunk d (∅ : Finset (Fin z))))
    (hl : ∀ j ∈ A, ∀ d, (if B (loss c A j d) then r else 0) = if d = c then x else y) :
    rowMass r b (trunk c A) B = A.card * (x + y) / totalRate r b (trunk c A) := by
  rw [rowMass_unresolved _ _ (unresolved_trunk c hA) hp, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  congr 1
  have hnull (d : Copy) : (if h : Permitted (trunk c A) (.inr d) then
      (if B (afterEvent _ _ (hp _ h)) then mutationRate (z := z) r b (.inr d) else 0) else 0) =
      0 := by
    split <;> rename_i H
    · rw [after_null ((permitted_null c d hA).1 H), ite_eq_right (hn _)]
    · rfl
  simp only [hnull, Finset.sum_const_zero, add_zero]
  have hreg (j : Fin z) : (∑ d : Copy, if h : Permitted (trunk c A) (.inl (j, d)) then
      (if B (afterEvent _ _ (hp _ h)) then mutationRate r b (.inl (j, d)) else 0) else 0) =
      if j ∈ A then x + y else 0 := by
    by_cases hj : j ∈ A
    · simp only [ite_eq_left hj, dite_eq_left ((permitted_loss c _ hA j).2 hj),
        after_loss hj, mutationRate, hl j hj, sum_copies]
    · simp [fun d => mt (permitted_loss c d hA j).1 hj, hj]
  simp [hreg, Finset.sum_ite_mem, nsmul_eq_mul, mul_add]

private lemma loss_trunk {z : ℕ} {c d : Copy} {A : Finset (Fin z)} (j : Fin z)
    (h : A = Finset.univ ∨ d ≠ c) : loss c A j d = trunk d.rev (A.erase j) := by
  funext k
  by_cases hk : k = j
  · simp [loss, trunk, hk]
  · by_cases hA : k ∈ A
    · simp [loss, trunk, Function.update, hk, hA]
    · have hn := h.resolve_left fun he => hA (he ▸ Finset.mem_univ _)
      have he := (copy_cases d c).resolve_left hn.symm
      simp [loss, trunk, Function.update, hk, hA, he]

private lemma loss_sub {z : ℕ} {A : Finset (Fin z)} (hA : A ≠ Finset.univ) (c : Copy)
    {j : Fin z} (hj : j ∈ A) : Subfunctionalized (loss c A j c) := by
  obtain ⟨k, hk⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.2 hA)
  have hkj : k ≠ j := fun e => hk (e ▸ hj)
  intro d
  rcases copy_cases c d with rfl | rfl
  · exact ⟨k, by simp [SoleCarrier, loss, Function.update, hkj, trunk, hk]⟩
  · exact ⟨j, by simp [SoleCarrier, loss]⟩

-- An unresolved path after `n` fixations has `z - n` shared indices left.
private def AtLevel {z : ℕ} (n : ℕ) (s : State z) : Prop :=
  ∃ (c : Copy) (A : Finset (Fin z)), A.Nonempty ∧ A.card + n = z ∧ s = trunk c A

private lemma initial_level {z : ℕ} (hz : 0 < z) : AtLevel 0 (initialState z) := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  exact ⟨0, Finset.univ, Finset.univ_nonempty, by simp, by funext j; simp [initialState, trunk]⟩

private lemma next_level {z n : ℕ} {s : State z} (hs : AtLevel n s) (r b : ℝ)
    (hp : ∀ e : Mutation z, Permitted s e → ∀ j, (mutationResult s e j).Nonempty) :
    rowMass r b s (fun t => ¬Resolved t ∧ ¬AtLevel (n + 1) t) = 0 := by
  obtain ⟨c, A, hA, hcard, rfl⟩ := hs
  have hc := count_losses r b c hA hp (fun t => ¬Resolved t ∧ ¬AtLevel (n + 1) t) 0 0
    (fun d h => h.1 (Or.inl (nonfunctionalized_empty_trunk d)))
  rw [hc] <;> simp only [add_zero, mul_zero, zero_div, ite_self]
  intro j hj d
  apply ite_eq_right
  intro ⟨hu, hn⟩
  by_cases h : A = Finset.univ ∨ d ≠ c
  · rw [loss_trunk j h] at hu hn
    have hne : (A.erase j).Nonempty := by
      by_contra! he
      rw [he] at hu
      exact hu (Or.inl (nonfunctionalized_empty_trunk _))
    exact hn ⟨_, _, hne, by have := Finset.card_erase_add_one hj; omega, rfl⟩
  · simp only [not_or, not_not] at h
    exact hu (Or.inr (h.2 ▸ loss_sub h.1 c hj))

private noncomputable def firstFactor (z : ℕ) (r b : ℝ) := (z : ℝ) * r / (b + z * r)

private noncomputable def laterFactor (k : ℕ) (r b : ℝ) := (k : ℝ) * r / (b + 2 * k * r)

private lemma initial_masses {z : ℕ} (hz : 2 ≤ z) (r b : ℝ)
    (hpos : ∀ s : State z, ¬Resolved s → 0 < totalRate r b s)
    (hp : ∀ e : Mutation z, Permitted (initialState z) e →
      ∀ j, (mutationResult (initialState z) e j).Nonempty) :
    rowMass r b (initialState z) (fun t => ¬Resolved t) = firstFactor z r b ∧
    rowMass r b (initialState z) Subfunctionalized = 0 := by
  obtain ⟨c, A, hA, hcard, hs⟩ := initial_level (show 0 < z by omega)
  have he : A = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
  rw [hs] at hp ⊢
  subst A
  constructor
  · rw [count_losses r b c hA hp _ r r, total_trunk r b c hA]
    · simp only [Finset.card_univ, Fintype.card_fin, ite_true, firstFactor]
      have H := hpos _ (unresolved_trunk c hA)
      rw [total_trunk _ _ _ hA] at H
      simp only [Finset.card_univ, Fintype.card_fin, ite_true] at H
      have hn : 0 < b + (z : ℝ) * r := by linarith
      apply (div_eq_div_iff H.ne' hn.ne').2
      ring
    · exact fun d H => H (Or.inl (nonfunctionalized_empty_trunk d))
    · intro j _ d
      rw [loss_trunk j (Or.inl rfl)]
      have hne : (Finset.univ.erase j).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega)
      simp [unresolved_trunk _ hne]
  · rw [count_losses r b c hA hp _ 0 0 (fun d => not_sub_trunk d ∅)]
    · simp
    · intro j _ d
      simp [loss_trunk j (Or.inl rfl), not_sub_trunk]

private lemma later_masses {z n : ℕ} {s : State z} (hs : AtLevel n s) (hn : 0 < n)
    (r b : ℝ) (hp : ∀ e : Mutation z, Permitted s e → ∀ j, (mutationResult s e j).Nonempty) :
    rowMass r b s Subfunctionalized = laterFactor (z - n) r b ∧
    (n + 1 < z → rowMass r b s (fun t => ¬Resolved t) = laterFactor (z - n) r b) := by
  obtain ⟨c, A, hA, hcard, rfl⟩ := hs
  have he : A ≠ Finset.univ := by rintro rfl; simp at hcard; omega
  have hval : z - n = A.card := by omega
  have hden : totalRate r b (trunk c A) = b + 2 * A.card * r := by
    rw [total_trunk _ _ _ hA, ite_eq_right he]; ring
  constructor
  · rw [count_losses r b c hA hp _ r 0 (fun d => not_sub_trunk d ∅)]
    · simp [hden, hval, laterFactor]
    · intro j hj d
      by_cases hd : d = c
      · subst d; simp [loss_sub he c hj]
      · simp [hd, loss_trunk j (Or.inr hd), not_sub_trunk]
  · intro hlt
    rw [count_losses r b c hA hp _ 0 r (fun d H => H (Or.inl (nonfunctionalized_empty_trunk d)))]
    · simp [hden, hval, laterFactor]
    · intro j hj d
      by_cases hd : d = c
      · subst d; simp [show Resolved (loss c A j c) from Or.inr (loss_sub he c hj)]
      · have hne : (A.erase j).Nonempty := Finset.card_pos.mp (by
          have := Finset.card_erase_add_one hj; omega)
        simp [hd, loss_trunk j (Or.inr hd), unresolved_trunk _ hne]

open MathlibExt.Probability.FiniteMarkovChain

private def atTime {z M : ℕ} (E : State z ≃ Fin (M + 1)) (n : ℕ) (B : State z → Prop) :
    Set (ℕ → Fin (M + 1)) := {ω | B (E.symm (ω n))}

private lemma meas_atTime {z M : ℕ} (E : State z ≃ Fin (M + 1)) (n : ℕ) (B : State z → Prop) :
    MeasurableSet (atTime E n B) := by
  change MeasurableSet ((fun ω : ℕ → Fin (M + 1) => ω n) ⁻¹' {j | B (E.symm j)})
  exact (measurable_pi_apply n) MeasurableSet.of_discrete

private lemma kernel_row {z M : ℕ} {E : State z ≃ Fin (M + 1)} {P : StochasticMatrix M}
    {r b : ℝ} (ht : ∀ s t, P.prob (E s) (E t) = transitionProbability r b s t)
    (i : Fin (M + 1)) (B : State z → Prop) :
    ((finiteChainKernel P i) {j | B (E.symm j)}).toReal = rowMass r b (E.symm i) B := by
  classical
  let T := Finset.univ.filter fun j => B (E.symm j)
  have he : (T : Set _) = {j | B (E.symm j)} := by ext; simp [T]
  rw [← he, finiteChainKernel_apply, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (P.nonneg _ _), T, Finset.sum_filter, rowMass]
  rw [← E.sum_comp]
  simp [← ht (E.symm i)]

-- Integrating the one-step Markov law on a past event with constant transition mass.
private lemma step_mass {z M : ℕ} {E : State z ≃ Fin (M + 1)} {P : StochasticMatrix M}
    {μ : Measure (ℕ → Fin (M + 1))} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ _}
    (hX : IsFiniteMarkovChain (fun n ω => ω n) P ℱ μ) {r b : ℝ}
    (ht : ∀ s t, P.prob (E s) (E t) = transitionProbability r b s t)
    (n : ℕ) {C : Set (ℕ → Fin (M + 1))} (hC : MeasurableSet[ℱ n] C) (B : State z → Prop)
    {q : ℝ} (hq : ∀ᵐ ω ∂μ, ω ∈ C → rowMass r b (E.symm (ω n)) B = q) :
    μ.real (C ∩ atTime E (n + 1) B) = μ.real C * q := by
  let S : Set (Fin (M + 1)) := {j | B (E.symm j)}
  have he : S.indicator (fun _ => (1 : ℝ)) ∘ (fun ω : ℕ → Fin (M + 1) => ω (n + 1)) =
      (atTime E (n + 1) B).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    exact (Set.indicator_comp_right (s := S) (g := fun _ => (1 : ℝ))
      (fun x : ℕ → Fin (M + 1) => x (n + 1)) (x := ω)).symm
  have h := hX.condExp_indicator (n := n) (B := S)
  rw [he] at h
  have hmeas := meas_atTime E (n + 1) B
  have hcond := setIntegral_condExp (μ := μ) (ℱ.le n)
    ((integrable_const (1 : ℝ)).indicator hmeas) hC
  have hval : ∀ᵐ ω ∂μ, ω ∈ C →
      μ[(atTime E (n + 1) B).indicator (fun _ => (1 : ℝ)) | ℱ n] ω = q := by
    filter_upwards [h, hq] with ω hw hqω hω
    exact hw.trans ((kernel_row ht _ B).trans (hqω hω))
  rw [setIntegral_congr_ae (ℱ.le n _ hC) hval, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hmeas, setIntegral_one_eq_measureReal] at hcond
  exact hcond.symm

private def Stays {z M : ℕ} (E : State z ≃ Fin (M + 1)) (ω : ℕ → Fin (M + 1)) : Prop :=
  ∀ n k, n ≤ k → Resolved (E.symm (ω n)) → ω k = ω n

section Chain

variable {z M : ℕ} {E : State z ≃ Fin (M + 1)} {P : StochasticMatrix M}
  {μ : Measure (ℕ → Fin (M + 1))} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ _}
  (hX : IsFiniteMarkovChain (fun n ω => ω n) P ℱ μ) {r b : ℝ}
  (ht : ∀ s t, P.prob (E s) (E t) = transitionProbability r b s t)

include hX ht

private lemma ae_stays : ∀ᵐ ω ∂μ, Stays E ω := by
  have step (n : ℕ) (i : Fin (M + 1)) : ∀ᵐ ω ∂μ,
      Resolved (E.symm i) → ω n = i → ω (n + 1) = i := by
    by_cases h : Resolved (E.symm i)
    · have hi : P.prob i i = 1 := by
        simpa [transitionProbability, h] using ht (E.symm i) (E.symm i)
      filter_upwards [hX.ae_stay_of_prob_eq_one hi n] with ω hw _
      exact hw
    · exact Filter.Eventually.of_forall fun _ hr => (h hr).elim
  filter_upwards [ae_all_iff.2 (fun n => ae_all_iff.2 (step n))] with ω hw
  intro n k hnk hr
  induction k, hnk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact hw k (ω n) hr ih

private lemma step_unresolved (n : ℕ) (B : State z → Prop) {q : ℝ}
    (hq : ∀ᵐ ω ∂μ, ¬Resolved (E.symm (ω n)) → rowMass r b (E.symm (ω n)) B = q) :
    μ.real (atTime E n (fun s => ¬Resolved s) ∩ atTime E (n + 1) B) =
      μ.real (atTime E n (fun s => ¬Resolved s)) * q :=
  step_mass hX ht n (hX.adapted n
    (MeasurableSet.of_discrete (s := {j | ¬Resolved (E.symm j)}))) B hq

omit hX ht in
private lemma unresolved_prev {n : ℕ} {ω : ℕ → Fin (M + 1)} (hw : Stays E ω)
    (hu : ¬Resolved (E.symm (ω (n + 1)))) : ¬Resolved (E.symm (ω n)) :=
  fun hr => hu (hw n _ (Nat.le_succ _) hr ▸ hr)

private lemma ae_level (hz : 2 ≤ z) (hi : ∀ᵐ ω ∂μ, ω 0 = E (initialState z))
    (hp : ∀ (s : State z) (e : Mutation z), Permitted s e → ∀ j, (mutationResult s e j).Nonempty)
    (n : ℕ) : ∀ᵐ ω ∂μ, ¬Resolved (E.symm (ω n)) → AtLevel n (E.symm (ω n)) := by
  induction n with
  | zero =>
    filter_upwards [hi] with ω H _
    simpa [H] using initial_level (show 0 < z by omega)
  | succ n ih =>
    let B (s : State z) := ¬Resolved s ∧ ¬AtLevel (n + 1) s
    have hzero := step_unresolved hX ht n B (q := 0) (by
      filter_upwards [ih] with ω H hu
      exact next_level (H hu) r b (hp _))
    rw [mul_zero, measureReal_eq_zero_iff] at hzero
    have hgood : ∀ᵐ ω ∂μ, ω ∉ atTime E n (fun s => ¬Resolved s) ∩ atTime E (n + 1) B := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
    filter_upwards [hgood, ae_stays hX ht] with ω H hw hu
    by_contra hn
    exact H ⟨unresolved_prev hw hu, hu, hn⟩

end Chain

private lemma hit_succ {z M : ℕ} {E : State z ≃ Fin (M + 1)} {ω : ℕ → Fin (M + 1)}
    (h : Stays E ω) (n : ℕ) : ω ∈ resolvedBySubAt z M E (n + 1) ↔
      ω ∈ atTime E n (fun s => ¬Resolved s) ∩ atTime E (n + 1) Subfunctionalized := by
  constructor
  · exact fun ⟨H, hs⟩ => ⟨H n (Nat.lt_succ_self n), hs⟩
  · rintro ⟨hu, hs⟩
    refine ⟨fun k hk hr => hu ?_, hs⟩
    rw [h k n (by omega) hr]
    exact hr

private lemma meas_hit {z M : ℕ} (E : State z ≃ Fin (M + 1)) (n : ℕ) :
    MeasurableSet (resolvedBySubAt z M E n) := by
  have he : resolvedBySubAt z M E n =
      (⋂ k, ⋂ (_ : k < n), atTime E k (fun s => ¬Resolved s)) ∩ atTime E n Subfunctionalized := by
    ext; simp [resolvedBySubAt, atTime]
  rw [he]
  exact (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => meas_atTime E k _).inter
    (meas_atTime E n _)

private lemma disjoint_hit {z M : ℕ} (E : State z ≃ Fin (M + 1)) {i j : ℕ} (h : i ≠ j) :
    Disjoint (resolvedBySubAt z M E i) (resolvedBySubAt z M E j) := by
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne h with h | h
  · exact hj.1 i h (Or.inr hi.2)
  · exact hi.1 j h (Or.inr hj.2)

-- By time `z` every path satisfying the invariant has resolved. The least resolved time
-- identifies the unique term in the finite union of first-preservation events.
private lemma eventual_events {z M : ℕ} {E : State z ≃ Fin (M + 1)} {ω : ℕ → Fin (M + 1)}
    (h : Stays E ω) (h0 : ¬Resolved (E.symm (ω 0))) (h1 : ¬Subfunctionalized (E.symm (ω 1)))
    (hz : Resolved (E.symm (ω z))) :
    (ω ∈ resolvedBySub z M E ↔ ω ∈ ⋃ i ∈ Finset.Icc 2 z, resolvedBySubAt z M E i) ∧
    (ω ∈ resolvedByNon z M E ↔ ω ∉ resolvedBySub z M E) := by
  classical
  have hex : ∃ n, Resolved (E.symm (ω n)) := ⟨z, hz⟩
  let i := Nat.find hex
  have hi : Resolved (E.symm (ω i)) := Nat.find_spec hex
  have hiz : i ≤ z := Nat.find_min' hex hz
  have hlt : ∀ k < i, ¬Resolved (E.symm (ω k)) := fun k hk => Nat.find_min hex hk
  have hs : ω ∈ resolvedBySub z M E ↔ Subfunctionalized (E.symm (ω i)) := by
    constructor
    · rintro ⟨n, hn⟩
      rwa [h i n (Nat.find_min' hex (Or.inr hn)) hi] at hn
    · exact fun H => ⟨i, H⟩
  constructor
  · constructor
    · intro H
      have H' := hs.mp H
      have hi0 : i ≠ 0 := fun e => h0 (e ▸ hi)
      have hi1 : i ≠ 1 := fun e => h1 (by simpa only [e] using H')
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hiz⟩, hlt, H'⟩
    · intro H
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp H
      exact ⟨j, hj.2⟩
  · rw [hs]
    constructor
    · rintro ⟨n, hn⟩
      rw [h i n (Nat.find_min' hex (Or.inl hn)) hi] at hn
      exact not_sub_of_non hn
    · exact fun H => ⟨i, hi.resolve_right H⟩

private lemma path_succ (z : ℕ) (r b : ℝ) (n : ℕ) :
    pathProbability z r b (n + 2) =
      pathProbability z r b (n + 1) * laterFactor (z - (n + 1)) r b := by
  simp only [pathProbability, laterFactor, show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel,
    Finset.prod_range_succ, Nat.sub_sub, mul_assoc]

private lemma first_resolution_law {z M : ℕ} (hz : 2 ≤ z) {r b : ℝ}
    {E : State z ≃ Fin (M + 1)} {P : StochasticMatrix M} {μ : Measure (ℕ → Fin (M + 1))}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ _} (hX : IsFiniteMarkovChain (fun n ω => ω n) P ℱ μ)
    (hi : ∀ᵐ ω ∂μ, ω 0 = E (initialState z))
    (hpos : ∀ s : State z, ¬Resolved s → 0 < totalRate r b s)
    (hp : ∀ (s : State z) (e : Mutation z), Permitted s e → ∀ j, (mutationResult s e j).Nonempty)
    (ht : ∀ s t, P.prob (E s) (E t) = transitionProbability r b s t) :
    (∀ i : ℕ, 2 ≤ i → i ≤ z → μ.real (resolvedBySubAt z M E i) = pathProbability z r b i) ∧
    (∀ᵐ ω ∂μ, ¬Resolved (E.symm (ω 0)) ∧ ¬Subfunctionalized (E.symm (ω 1)) ∧
      Resolved (E.symm (ω z))) := by
  let U (n : ℕ) := atTime E n (fun s => ¬Resolved s)
  have hl := ae_level hX ht hz hi hp
  have hu0 : ∀ᵐ ω ∂μ, ω ∈ U 0 := by
    obtain ⟨c, A, hA, _, hs⟩ := initial_level (show 0 < z by omega)
    filter_upwards [hi] with ω H
    change ¬Resolved (E.symm (ω 0))
    simpa [H, hs] using unresolved_trunk c hA
  have hm0 : μ.real (U 0) = 1 := by
    rw [measureReal_congr (t := Set.univ) (hu0.mono fun _ hw => iff_true_intro hw),
      probReal_univ]
  have hUU (n : ℕ) : μ.real (U (n + 1)) = μ.real (U n ∩ U (n + 1)) := by
    apply measureReal_congr
    filter_upwards [ae_stays hX ht] with ω hw
    exact ⟨fun hu => ⟨unresolved_prev hw hu, hu⟩, And.right⟩
  have hfirst := initial_masses hz r b hpos (hp _)
  have hbase : μ.real (U 1) = firstFactor z r b := by
    rw [hUU 0, step_unresolved hX ht, hm0, one_mul]
    filter_upwards [hi] with ω H _
    simpa [H] using hfirst.1
  -- Before the last shared index, a further loss on the same copy keeps the chain unresolved.
  have hsurv (n : ℕ) (hn : n + 1 < z) : μ.real (U (n + 1)) = pathProbability z r b (n + 1) := by
    induction n with
    | zero => simpa [pathProbability, firstFactor] using hbase
    | succ n ih =>
      rw [hUU, step_unresolved hX ht, ih (by omega), path_succ]
      filter_upwards [hl (n + 1)] with ω H hu
      exact (later_masses (H hu) (by omega) r b (hp _)).2 hn
  constructor
  · intro i hi2 hiz
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
    have he := measureReal_congr ((ae_stays hX ht).mono fun _ hw => hit_succ hw (n + 1))
    rw [he, step_unresolved hX ht, hsurv n (by omega), path_succ]
    filter_upwards [hl (n + 1)] with ω H hu
    exact (later_masses (H hu) (by omega) r b (hp _)).1
  · have h1 := step_unresolved hX ht 0 Subfunctionalized (q := 0) (by
      filter_upwards [hi] with ω H _
      simpa [H] using hfirst.2)
    rw [mul_zero, measureReal_eq_zero_iff] at h1
    have hnot : ∀ᵐ ω ∂μ, ω ∉ U 0 ∩ atTime E 1 Subfunctionalized := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h1
    filter_upwards [hu0, hnot, hl z] with ω h0 H hlevel
    refine ⟨h0, fun hs => H ⟨h0, hs⟩, ?_⟩
    by_contra h
    obtain ⟨_, A, hA, hc, _⟩ := hlevel h
    have := Finset.card_pos.mpr hA
    omega

/-- The probability of duplicate-gene preservation by subfunctionalization. Let `z ≥ 2`,
`μ_r > 0` and `μ_c > 0`, and let `X` be the fixation chain of the DDC model with `z`
subfunctions and rates `μ_r` and `μ_c`, realized as the coordinate process on discrete
path space with the transition probabilities of `transitionProbability`. For
`2 ≤ i ≤ z`, the probability that `X` is first resolved, by subfunctionalization, at the
`i`-th fixation is `pathProbability z μ_r μ_c i`. The probability that `X` is
resolved by subfunctionalization is `totalProbability z μ_r μ_c`, and the probability
that it is resolved by nonfunctionalization is `1` minus that. In particular, for
`z = 2` the subfunctionalization probability is `2 * (μ_r / (μ_c + 2 * μ_r)) ^ 2`.

Sources: A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait,
"Preservation of duplicate genes by complementary, degenerative mutations", Genetics
151 (1999), 1531–1545, https://doi.org/10.1093/genetics/151.4.1531: "The probability
of subfunctionalization", pp. 1534–1535, (1)–(4). M. Lynch and A. Force, "The
probability of duplicate gene preservation by subfunctionalization", Genetics 154
(2000), 459–473, https://doi.org/10.1093/genetics/154.1.459: p. 462 (`P_n` and `P_s`);
"Two subfunctions", (2), p. 463, and (3), p. 464; "Additional subfunctions", (4)–(6),
pp. 464–466, and Figure 6, p. 466. -/
public theorem subfunctionalization_probability
    (z : ℕ) (hz : 2 ≤ z) (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r) (hμ_c : 0 < μ_c)
    (M : ℕ) (encode : State z ≃ Fin (M + 1)) (P : StochasticMatrix M)
    (μ : Measure (ℕ → Fin (M + 1)))
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (M + 1))))
    (hprob : IsProbabilityMeasure μ)
    (hchain : MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain
      (fun n ω => ω n) P ℱ μ)
    (hinit : ∀ᵐ ω ∂μ, ω 0 = encode (initialState z))
    (htotal : ∀ s : State z, ¬Resolved s → 0 < totalRate μ_r μ_c s)
    (hperm : ∀ (s : State z) (e : Mutation z), Permitted s e →
      ∀ j, (mutationResult s e j).Nonempty)
    (htrans : ∀ s t : State z,
      P.prob (encode s) (encode t) = transitionProbability μ_r μ_c s t) :
    (∀ i : ℕ, 2 ≤ i → i ≤ z →
      (μ (resolvedBySubAt z M encode i)).toReal = pathProbability z μ_r μ_c i) ∧
    (μ (resolvedBySub z M encode)).toReal = totalProbability z μ_r μ_c ∧
    (μ (resolvedByNon z M encode)).toReal = 1 - totalProbability z μ_r μ_c ∧
    (z = 2 → totalProbability z μ_r μ_c = 2 * (μ_r / (μ_c + 2 * μ_r)) ^ 2) := by
  classical
  have := hprob
  obtain ⟨hfirst, hend⟩ := first_resolution_law hz hchain hinit htotal hperm htrans
  have he := (ae_stays hchain htrans).and hend
  let H := resolvedBySubAt z M encode
  have hs : resolvedBySub z M encode =ᵐ[μ] ⋃ i ∈ Finset.Icc 2 z, H i :=
    he.mono fun _ ⟨hw, h0, h1, hz'⟩ => (eventual_events hw h0 h1 hz').1
  have hn : resolvedByNon z M encode =ᵐ[μ] (resolvedBySub z M encode)ᶜ :=
    he.mono fun _ ⟨hw, h0, h1, hz'⟩ => (eventual_events hw h0 h1 hz').2
  have hm : MeasurableSet (resolvedBySub z M encode) := by
    have h : resolvedBySub z M encode = ⋃ n, atTime encode n Subfunctionalized := by
      ext; simp [resolvedBySub, atTime]
    exact h ▸ MeasurableSet.iUnion fun n => meas_atTime encode n _
  have htotalSub : μ.real (resolvedBySub z M encode) = totalProbability z μ_r μ_c := by
    rw [measureReal_congr hs, measureReal_biUnion_finset
      (fun _ _ _ _ hij => disjoint_hit encode hij) (fun i _ => meas_hit encode i)]
    exact Finset.sum_congr rfl fun i hi =>
      hfirst i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  refine ⟨hfirst, htotalSub, (measureReal_congr hn).trans ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hm, htotalSub]
  · rintro rfl
    have hd : μ_c + 2 * μ_r ≠ 0 := ne_of_gt (add_pos hμ_c (mul_pos (by norm_num) hμ_r))
    norm_num [totalProbability, pathProbability, Finset.prod_range_succ]
    field_simp [hd]

end WantedExt.Biology.DDCSubfunctionalizationProbabilityWanted
