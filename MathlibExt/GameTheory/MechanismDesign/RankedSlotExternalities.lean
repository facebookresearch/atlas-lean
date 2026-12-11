/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Slot payments by rank with fixed click rates

One bidder can be inserted at any of the ranks in an ordered list of rivals. The last rank
represents not receiving a slot and has click rate zero in the auction. All values and bids
are per click. Multiplication by the slot's rate converts a price to an expected payment per
impression. The model is a fixed numerical mechanism, without a distribution over bids.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.5, (15.3)–(15.4), p. 275, Lemmas 15.5.2–15.5.3, pp. 277–278, and Exercise 15.5, p. 286. The exercise provides rates and values and asks about both auctions. The finite rank formulation, numerical payments, explicit bid profiles and deviation checks below are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RankedSlots

open Finset Function

variable {k : ℕ}

/-- **VCG charge per impression at an insertion rank.**
For $k$ slots and one bidder facing $k$ rivals, let $c$ list slot click rates in decreasing
order followed by zero, and $o$ the rivals' bids per click in decreasing order. Inserting the
bidder at rank $p$ charges the sum of each displaced rival's bid times its decrease in click
rate. At the last rank there is no allocation and no charge. The formula itself uses real
arrays, including tied rates or bids, and involves no division by a click rate.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.3), p. 275. The insertion-rank formulation and its finite externality identity are proved here. -/
noncomputable def vcg (c : Fin (k + 1) → ℝ) (o : Fin k → ℝ) (p : Fin (k + 1)) : ℝ :=
  ∑ j, if p ≤ j.castSucc then (c j.castSucc - c j.succ) * o j else 0

/-- **GSP price per click at an insertion rank.**
Against the $k$ actual rival bids, ordered from highest to lowest, a bidder inserted at a
winning rank pays the displaced rival's bid per click. At the last (unassigned) rank define
the charge to be zero. No assumption equating reported bids with true values is made.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.5.2, p. 277 (next-ranked bid price). The explicit insertion and unassigned-rank conventions and their consequences are proved here. -/
noncomputable def gsp (o : Fin k → ℝ) (p : Fin (k + 1)) : ℝ :=
  if hp : p.val < k then o ⟨p.val, hp⟩ else 0

private lemma removal (c : Fin (k + 1) → ℝ) (o : Fin k → ℝ) (p : Fin (k + 1)) :
    vcg c o p = (∑ j, c j.castSucc * o j) - ∑ j, c (p.succAbove j) * o j := by
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _
  by_cases h : p ≤ j.castSucc
  · rw [ite_eq_left h, Fin.succAbove_of_le_castSucc _ _ h]; ring
  · rw [ite_eq_right h, Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h), sub_self]

/-- **Ordered slot allocation and the externality of a bidder's presence.**
For decreasing real slot rates $c$ and rival bids $o$, with a final dummy rank, the VCG
impression charge at $p$ equals the greatest rival welfare possible when that bidder is
absent minus rival welfare with the bidder at $p$. The absent optimization ranges over all
permutations of the remaining bidders, not just the original assignment. If the full report
list is ordered, the full assignment likewise maximizes reported welfare over all permutations.
In the auction the rates are nonnegative and the dummy rate is zero; neither is needed for
these ordering and difference identities.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, §15.5 and (15.3), p. 275 (ordered assignment and displacement externality). The attained permutation optima and algebraic identity for weakly ordered real arrays are proved here. -/
theorem ranked_externality (c : Fin (k + 1) → ℝ) (o : Fin k → ℝ) (hc : Antitone c)
    (ho : Antitone o) (p : Fin (k + 1)) :
    IsGreatest (Set.range (fun σ : Equiv.Perm (Fin k) => ∑ j, c j.castSucc * o (σ j)))
      (vcg c o p + ∑ j, c (p.succAbove j) * o j) ∧
    ∀ b : Fin (k + 1) → ℝ, Antitone b →
      IsGreatest (Set.range (fun σ : Equiv.Perm (Fin (k + 1)) => ∑ j, c j * b (σ j)))
        (∑ j, c j * b j) := by
  rw [removal, sub_add_cancel]; constructor
  · refine ⟨⟨Equiv.refl _, rfl⟩, ?_⟩; rintro _ ⟨σ, rfl⟩
    have h := (hc.comp_monotone Fin.strictMono_castSucc.monotone).monovary ho
    exact h.sum_mul_comp_perm_le_sum_mul
  · intro b hb; refine ⟨⟨Equiv.refl _, rfl⟩, ?_⟩; rintro _ ⟨σ, rfl⟩
    exact (hc.monovary hb).sum_mul_comp_perm_le_sum_mul

private lemma utility_eq (c : Fin (k + 1) → ℝ) (o : Fin k → ℝ) (v : ℝ) (p : Fin (k + 1)) :
    c p * v - vcg c o p =
      (∑ j, c j * p.insertNth (α := fun _ => ℝ) v o j) - ∑ j, c j.castSucc * o j := by
  rw [removal, Fin.sum_univ_succAbove (fun j => c j * p.insertNth (α := fun _ => ℝ) v o j) p]
  simp; ring

/-- **Truthful VCG reporting is optimal against every rival bid list.**
Let the slot rates decrease with rank, append the outside rank, and fix the rival bids per
click and the bidder's value $v$. If inserting $v$ at $p$ puts the bids in decreasing order,
then its expected utility there is at least its utility at every other insertion rank $q$.
Thus no unilateral bid can improve utility, regardless of its new rank or the ordering of
equal bids. The comparison is stronger than restricting to ranks attainable by a strict bid.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemma 15.5.2, p. 277 (truthfulness and no envy). The every-insertion-rank comparison on real arrays, not a claim about alternate bidders' prices, is proved here. -/
theorem truthful_rank (c : Fin (k + 1) → ℝ) (o : Fin k → ℝ) (v : ℝ) (p : Fin (k + 1))
    (hc : Antitone c) (hb : Antitone (p.insertNth (α := fun _ => ℝ) v o)) (q : Fin (k + 1)) :
    c q * v - vcg c o q ≤ c p * v - vcg c o p := by
  let σ := (finSuccEquiv' q).trans (finSuccEquiv' p).symm
  have eq (j : Fin (k + 1)) : q.insertNth (α := fun _ => ℝ) v o j =
      p.insertNth (α := fun _ => ℝ) v o (σ j) := by
    refine Fin.succAboveCases q ?_ (fun t => ?_) j <;> simp [σ]
  rw [utility_eq, utility_eq]; apply sub_le_sub_right
  simp_rw [eq]; exact (hc.monovary hb).sum_mul_comp_perm_le_sum_mul

private lemma sorted_rivals {b : Fin (k + 1) → ℝ} (hb : Antitone b) (i : Fin (k + 1))
    (x : ℝ) (σ : Equiv.Perm (Fin (k + 1))) (hd : Antitone (update b i x ∘ σ)) :
    (update b i x ∘ σ) ∘ (σ.symm i).succAbove = b ∘ i.succAbove := by
  let q := σ.symm i
  let e : {j // j ≠ q} ≃ {j // j ≠ i} := σ.subtypeEquiv (fun j => by
    change (j ≠ σ.symm i) ↔ σ j ≠ i; exact not_congr σ.eq_symm_apply)
  let τ := ((finSuccAboveEquiv q).trans e).trans (finSuccAboveEquiv i).symm
  have label (j : Fin k) : i.succAbove (τ j) = σ (q.succAbove j) := by
    have z := (finSuccAboveEquiv i).apply_symm_apply (e (finSuccAboveEquiv q j))
    exact congrArg Subtype.val z
  let o := b ∘ i.succAbove
  have t : (update b i x ∘ σ) ∘ q.succAbove = o ∘ τ := by
    funext j; change update b i x (σ (q.succAbove j)) = b (i.succAbove (τ j))
    rw [← label, update_of_ne (i.succAbove_ne _)]
  have h := hd.comp_monotone (Fin.strictMono_succAbove q).monotone
  change Antitone ((update b i x ∘ σ) ∘ q.succAbove) at h; rw [t] at h
  have orig : Antitone (o ∘ Equiv.refl _) := hb.comp_monotone (Fin.strictMono_succAbove i).monotone
  exact t.trans (Tuple.unique_antitone h orig)

/-- **Actual unilateral VCG bid changes under any consistent sorting of ties.**
Let the real rates and original per-click reports be decreasing, with $k+1$ bidders (rank $k$
represents no slot). Fix any bidder and hold its true value at its original report. Update only
that bidder's report to any real number and allocate by any permutation sorting the new bids.
Recomputing its VCG impression price at its new rank cannot improve its true expected utility.
Restricting to nonnegative reports, click probabilities and a zero outside rate recovers the
auction comparison. Tied competitors need not retain their previous labels' relative order.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemma 15.5.2, p. 277 (VCG truthfulness). The updated-bid, arbitrary sorting permutation statement with explicit removal and real arrays is proved here. -/
theorem truthful_report (c b : Fin (k + 1) → ℝ) (hc : Antitone c) (hb : Antitone b)
    (i : Fin (k + 1)) (x : ℝ) (σ : Equiv.Perm (Fin (k + 1))) (hd : Antitone (update b i x ∘ σ)) :
    let q := σ.symm i
    c q * b i - vcg c ((update b i x ∘ σ) ∘ q.succAbove) q ≤
      c i * b i - vcg c (b ∘ i.succAbove) i := by
  dsimp only; rw [sorted_rivals hb i x σ hd]
  apply truthful_rank _ _ _ _ hc
  change Antitone (i.insertNth (b i) (i.removeNth b)); rw [Fin.insertNth_self_removeNth]; exact hb

/-- **Comparison at the same ordered reports, including zero-rate slots.**
For a decreasing rate schedule ending at zero and nonnegative decreasing rival bids, the
VCG payment per impression lies between zero and the GSP payment at each insertion rank.
At a positive-rate rank the VCG price per click is uniquely the impression charge divided by
that rate. A zero-rate rank has zero expected payment, so a per-click price cannot be inferred
by division there. This compares mechanisms on identical reports, not arbitrary equilibria.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, (15.3)–(15.4), p. 275, and §15.5.2, p. 277 (the two charging rules). The common-report bounds, positive-rate uniqueness and zero-rate conclusion are proved here. -/
theorem payment_bounds (c : Fin (k + 1) → ℝ) (o : Fin k → ℝ) (p : Fin (k + 1))
    (hc : Antitone c) (last : c (Fin.last k) = 0) (ho : Antitone o) (hn : ∀ j, 0 ≤ o j) :
    0 ≤ vcg c o p ∧ vcg c o p ≤ c p * gsp o p ∧
      (0 < c p → ∀ price, c p * price = vcg c o p ↔ price = vcg c o p / c p) ∧
      (c p = 0 → vcg c o p = 0) := by
  let t := gsp o p
  have const : vcg c (fun _ => t) p = c p * t := by
    rw [removal, ← sum_mul, ← sum_mul]
    have e := (Fin.sum_univ_castSucc c).symm.trans (Fin.sum_univ_succAbove c p)
    rw [last, add_zero] at e; rw [e]; ring
  have hdiff (j : Fin k) : 0 ≤ c j.castSucc - c j.succ :=
    sub_nonneg.mpr (hc (Fin.castSucc_le_succ j))
  have nonneg : 0 ≤ vcg c o p := by
    apply sum_nonneg; intro j _; split_ifs
    · exact mul_nonneg (hdiff j) (hn j)
    · exact le_rfl
  have bound : vcg c o p ≤ c p * t := by
    rw [← const]; apply sum_le_sum; intro j _; split_ifs with h
    · apply mul_le_mul_of_nonneg_left _ (hdiff j)
      have hp : p.val < k := lt_of_le_of_lt (show p.val ≤ j.val from h) j.isLt
      dsimp [t, gsp]; rw [dite_eq_left hp]; exact ho h
    · exact le_rfl
  refine ⟨nonneg, bound, fun pos price => ?_, fun hz => ?_⟩
  · rw [eq_div_iff pos.ne', mul_comm]
  · rw [hz, zero_mul] at bound; exact le_antisymm bound nonneg

private lemma sort_id (b : Fin 4 → ℝ) (h : Antitone b) : Tuple.sortDesc b = Equiv.refl _ := by
  symm; apply Tuple.eq_sortDesc_iff.mpr; exact ⟨h, fun _ _ le _ => le⟩

/-- **Exercise payments under truthful VCG and under GSP with truthful bids.**
Three slots have rates $8/100,3/100,1/100$; a fourth rank receives no clicks. The bidders'
ordered per-click values are $10,8,2,1$. If their reports equal these values the slots go to
the first three bidders in order. For all four ranks the VCG impression charges are
$(45,5,1,0)/100$, corresponding to click prices $(45/8,5/3,1,0)$. GSP on the same *reports*
charges click prices $(8,2,1,0)$ and impression amounts $(64,6,1,0)/100$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.5, p. 286 (rates, values and allocation/payment questions), (15.3)–(15.4), p. 275, and §15.5.2, p. 277. All numbers, the conditional GSP calculation and the outside-rank convention are proved here. -/
theorem exercise_charges : let c : Fin 4 → ℝ := ![8 / 100, 3 / 100, 1 / 100, 0]
    let v : Fin 4 → ℝ := ![10, 8, 2, 1]
    Tuple.sortDesc v = Equiv.refl _ ∧ ∀ i : Fin 4,
      let o := v ∘ i.succAbove
      vcg c o i = ![45 / 100, 5 / 100, 1 / 100, 0] i ∧
      vcg c o i = c i * ![45 / 8, 5 / 3, 1, 0] i ∧
      gsp o i = ![8, 2, 1, 0] i ∧ c i * gsp o i = ![64 / 100, 6 / 100, 1 / 100, 0] i := by
  dsimp only; constructor
  · apply sort_id; intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i; fin_cases i <;>
      norm_num [vcg, gsp, Fin.sum_univ_three, Fin.succAbove, Function.comp]

/-- **A GSP equilibrium matching VCG, and a profitable deviation from truthful GSP.**
In the three-slot exercise with fixed values $(10,8,2,1)$, submitting $(10,45/8,5/3,1)$ to
GSP preserves the order and reproduces the truthful VCG impression charges. No bidder can
improve even by choosing any alternative rank against the same ordered rivals. In contrast,
if all bid their values, bidder zero can change its bid from ten to seven: it moves from
first to second, raising its utility per impression from $16/100$ to $24/100$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.5, p. 286 (numerical inputs and questions), and Lemma 15.5.3, p. 278 (VCG-matching GSP bids). The specific equilibrium, every rank comparison and the separate bid-seven deviation for these inputs are proved here. -/
theorem exercise_gsp_incentives : let c : Fin 4 → ℝ := ![8 / 100, 3 / 100, 1 / 100, 0]
    let v : Fin 4 → ℝ := ![10, 8, 2, 1]
    let b : Fin 4 → ℝ := ![10, 45 / 8, 5 / 3, 1]
    let d := update v 0 7
    Tuple.sortDesc b = Equiv.refl _ ∧
    (∀ i : Fin 4, let o := b ∘ i.succAbove
      c i * gsp o i = vcg c (v ∘ i.succAbove) i ∧
        ∀ q : Fin 4, c q * (v i - gsp o q) ≤ c i * (v i - gsp o i)) ∧
    Tuple.sortDesc d = Equiv.swap 0 1 ∧
      (let o := v ∘ (0 : Fin 4).succAbove
       c 0 * (v 0 - gsp o 0) = 16 / 100 ∧ c 1 * (v 0 - gsp o 1) = 24 / 100) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · apply sort_id; intro i j h; fin_cases i <;> fin_cases j <;> norm_num at *
  · intro i; fin_cases i <;> constructor
    all_goals try (intro q; fin_cases q)
    all_goals norm_num [gsp, vcg, Fin.sum_univ_three, Fin.succAbove, Function.comp]
  · symm; apply Tuple.eq_sortDesc_iff.mpr; constructor
    · intro i j le; fin_cases i <;> fin_cases j <;>
        norm_num [Function.comp, Equiv.swap_apply_def] at *
    · intro i j le eq; fin_cases i <;> fin_cases j <;>
        norm_num [Function.comp, Equiv.swap_apply_def] at *
  · norm_num [gsp, Fin.succAbove, Function.comp]

/-- **The exercise GSP equilibrium resists every unilateral submitted bid.**
At fixed per-click values $(10,8,2,1)$, bids $(10,45/8,5/3,1)$ and slot rates
$(8/100,3/100,1/100)$, no bidder can gain by replacing its bid by any nonnegative real
number. The new ranking may be any ordering consistent with the submitted bids, including
at ties. The new slot, rate and next-ranked rival bid are evaluated after the replacement.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Lemma 15.5.3, p. 278 (equilibrium bidding construction), and Exercise 15.5, p. 286 (values and rates). The concrete equilibrium with every unilateral report, even real bids outside the nonnegative domain, and its tie-robust verification are proved here. -/
theorem exercise_gsp_nash : let c : Fin 4 → ℝ := ![8 / 100, 3 / 100, 1 / 100, 0]
    let v : Fin 4 → ℝ := ![10, 8, 2, 1]
    let b : Fin 4 → ℝ := ![10, 45 / 8, 5 / 3, 1]
    ∀ (i : Fin 4) (x : ℝ) (σ : Equiv.Perm (Fin 4)), Antitone (update b i x ∘ σ) →
      let q := σ.symm i
      c q * (v i - gsp ((update b i x ∘ σ) ∘ q.succAbove) q) ≤
        c i * (v i - gsp (b ∘ i.succAbove) i) := by
  intro c v b i x σ hd
  have hb : Antitone b := by intro a z h; fin_cases a <;> fin_cases z <;> norm_num [b] at *
  dsimp only; rw [sorted_rivals hb i x σ hd]
  exact (exercise_gsp_incentives.2.1 i).2 _

end MathlibExt.GameTheory.RankedSlots
