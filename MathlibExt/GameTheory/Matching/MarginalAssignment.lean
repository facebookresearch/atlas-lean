/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Lattice.Fold
import MathlibExt.Analysis.Convex.LinearProgrammingFiniteIndices
import MathlibExt.Combinatorics.SquareAssignment
import Mathlib.Tactic

/-!
# Marginal assignment welfare and extremal item prices

**Reoptimizing with a zero row or column determines the two extremal payoff splits.**
In a finite square market with nonnegative real values, compare optimal assignment welfare
before and after setting one buyer's entire row, or one item's entire column, to zero.
The row losses are simultaneous highest buyer utilities. The column losses are simultaneous
highest item prices. The other half of either split follows by subtracting from the value
on any edge of an optimal assignment. No matched edge or pair of indices is deleted.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.2.6 and Corollary 17.2.9, pp. 302–304,
state the marginal-welfare formulas. The proof here uses a truncated row and assignment LP
duality, not an assumption that the original assignment remains optimal.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.MarginalAssignment

open Finset
open scoped Matrix
open MathlibExt.Combinatorics.SquareAssignment

variable {I : Type*}

/-- **Nonnegative utility and item prices supporting a perfect assignment.**
For a real table $V$, an assignment bijection $M$, buyer utilities $u$ and item prices $p$,
require nonnegative payoffs on both sides, enough combined payoff to cover every edge, and
exact division of value on each assigned edge. Thus each buyer receives a utility-maximizing
item and can afford it. There is no prescribed total payment or normalization by a constant.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.2.1 and Lemma 17.2.2, p. 301, relate
nonnegative demand utilities to tight assignment covers. This predicate encodes that split. -/
structure Split (V : I → I → ℝ) (M : Equiv.Perm I) (u p : I → ℝ) : Prop where
  buyer : ∀ i, 0 ≤ u i
  item : ∀ j, 0 ≤ p j
  cover : ∀ i j, V i j ≤ u i + p j
  tight : ∀ i, V i (M i) = u i + p (M i)

/-- **A supporting split is equivalent to demand at nonnegative prices.**
For a square real valuation table, a bijection and two payoff vectors, a split is supported
exactly when prices are nonnegative, each utility is its buyer's assigned net value, that
net value is nonnegative, and no other item gives the buyer a larger net value. The item
choice permits ties. This identifies the prices in the marginal formulas with demand prices.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.2.1 and Lemma 17.2.2, p. 301, give the
demand and assigned-utility conditions. Their equivalence to this split is checked here. -/
theorem split_iff_demand {V : I → I → ℝ} {M : Equiv.Perm I} {u p : I → ℝ} : Split V M u p ↔
    (∀ j, 0 ≤ p j) ∧ ∀ i, u i = V i (M i) - p (M i) ∧ 0 ≤ u i ∧ ∀ j, V i j - p j ≤ u i := by
  constructor
  · intro h; exact ⟨h.item, fun i => ⟨by linarith [h.tight i], h.buyer i,
      fun j => sub_le_iff_le_add.mpr (h.cover i j)⟩⟩
  · rintro ⟨pp, hu⟩
    exact ⟨fun i => (hu i).2.1, pp, fun i j => sub_le_iff_le_add.mp ((hu i).2.2 j),
      fun i => by linarith [(hu i).1]⟩

/-- **Keep all indices but replace one buyer's valuation row by zero.**
In a square real table $V$ the selected buyer $i$ now values every item at zero. Other
buyers' rows are unchanged. A subsequent optimization still ranges over all perfect
assignments, so the items allocated to the other buyers may change.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.2.6, p. 302, specifies this zero-row market.
The operation on the full table is defined here. -/
noncomputable def zeroRow (V : I → I → ℝ) (i k j : I) : ℝ := by
  classical exact if k = i then 0 else V k j

/-- **Keep all indices but replace one item's valuation column by zero.**
In a square real table $V$ the selected item $j$ is worth zero to every buyer. The other
columns remain unchanged. This is not removal of both a buyer and its originally assigned
item, and the modified market may use a different welfare-maximizing assignment.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Corollary 17.2.9, p. 304, specifies the zero-column
market. It is encoded here by transposing the row operation. -/
noncomputable def zeroCol (V : I → I → ℝ) (j : I) := Function.swap (zeroRow (Function.swap V) j)

variable [Fintype I]

/-- **Optimal full assignment welfare.**
For a finite square real valuation matrix, maximize the sum of assigned entries over all
permutations. This takes the value of an actual perfect assignment, even for a tied
optimum. With no indices the sole assignment has value zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.2.6, p. 302, compares maximum matching
weights before and after changing valuations. Their finite maximum is defined here. -/
noncomputable def welfare (V : I → I → ℝ) : ℝ := by
  classical exact univ.sup' univ_nonempty (fun M : Equiv.Perm I => ∑ k, V k (M k))

private theorem bound (V : I → I → ℝ) (M : Equiv.Perm I) : (∑ k, V k (M k)) ≤ welfare V := by
  classical exact le_sup' (fun N : Equiv.Perm I => ∑ k, V k (N k)) (mem_univ M)

private theorem attained (V : I → I → ℝ) : ∃ M : Equiv.Perm I, (∑ k, V k (M k)) = welfare V := by
  classical
  obtain ⟨M, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun M : Equiv.Perm I => ∑ k, V k (M k))
  exact ⟨M, h.symm⟩

private theorem cover_bound {V : I → I → ℝ} {u p : I → ℝ} (hc : ∀ i j, V i j ≤ u i + p j) :
    welfare V ≤ (∑ i, u i) + ∑ j, p j := by
  obtain ⟨M, eq⟩ := attained V
  rw [← eq, ← Equiv.sum_comp M p, ← sum_add_distrib]; exact sum_le_sum fun i _ => hc i _

private theorem tight_total {V : I → I → ℝ} {M : Equiv.Perm I} {u p : I → ℝ} (s : Split V M u p) :
    welfare V = (∑ i, u i) + ∑ j, p j := by
  apply le_antisymm (cover_bound s.cover)
  simpa [s.tight, sum_add_distrib, Equiv.sum_comp] using bound V M

private theorem on_opt {V : I → I → ℝ} {M : Equiv.Perm I} {u p : I → ℝ}
    (hc : ∀ i j, V i j ≤ u i + p j) (eq : welfare V = (∑ i, u i) + ∑ j, p j)
    (opt : (∑ i, V i (M i)) = welfare V) (i : I) : V i (M i) = u i + p (M i) := by
  apply (sum_eq_sum_iff_of_le (fun k _ => hc k (M k))).mp _ i (mem_univ _)
  rw [sum_add_distrib, Equiv.sum_comp M p, opt, eq]

-- Use equality constraints (in both signs) for the row and column sums of a square
-- assignment. The existing permutation bound on doubly stochastic matrices identifies
-- its optimal value. Shift the free dual variables to nonnegative prices and utilities.
private theorem exists_cover (V : I → I → ℝ) (pos : ∀ i j, 0 ≤ V i j) :
    ∃ u p : I → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ p j) ∧ (∀ i j, V i j ≤ u i + p j) ∧
      welfare V = (∑ i, u i) + ∑ j, p j := by
  classical
  cases isEmpty_or_nonempty I with
  | inl _ =>
    refine ⟨0, 0, fun i => isEmptyElim i, fun j => isEmptyElim j, fun i => isEmptyElim i, ?_⟩
    obtain ⟨M, eq⟩ := attained V; simpa using eq.symm
  | inr _ =>
    let E (s : I ⊕ I) (k : I × I) : ℝ := s.elim (fun i => if i = k.1 then 1 else 0)
      (fun j => if j = k.2 then 1 else 0)
    let A : Matrix (Bool × (I ⊕ I)) (I × I) ℝ := fun s k => if s.1 then -E s.2 k else E s.2 k
    let b (s : Bool × (I ⊕ I)) : ℝ := if s.1 then -1 else 1
    let c (k : I × I) := V k.1 k.2
    have rows (x : I × I → ℝ) (i : I) :
        E (.inl i) ⬝ᵥ x = ∑ j, x (i, j) := by
      simp only [dotProduct, E, Fintype.sum_prod_type, Sum.elim_inl, ite_mul, one_mul, zero_mul]
      rw [sum_comm]; simp
    have cols (x : I × I → ℝ) (j : I) :
        E (.inr j) ⬝ᵥ x = ∑ i, x (i, j) := by
      simp [dotProduct, E, Fintype.sum_prod_type, ite_mul]
    have upper (x : I × I → ℝ) : (∀ s, (A *ᵥ x) s ≤ b s) ↔
        (∀ i, (∑ j, x (i, j)) = 1) ∧ ∀ j, (∑ i, x (i, j)) = 1 := by
      have plus (s) : (A *ᵥ x) (false, s) = E s ⬝ᵥ x := rfl
      have minus (s) : (A *ᵥ x) (true, s) = -(E s ⬝ᵥ x) := by
        simp [Matrix.mulVec, dotProduct, A, Finset.sum_neg_distrib]
      constructor
      · intro h
        have eq (s) : E s ⬝ᵥ x = 1 := le_antisymm (by simpa [plus, b] using h (false, s))
          (by simpa [minus, b] using h (true, s))
        exact ⟨fun i => (rows x i).symm.trans (eq _), fun j => (cols x j).symm.trans (eq _)⟩
      · rintro ⟨hr, hc⟩ ⟨s,(i|j)⟩ <;> cases s <;> simp [plus, minus, b, rows, cols, hr, hc]
    have feasible : ∃ x, (∀ k, 0 ≤ x k) ∧ ∀ s, (A *ᵥ x) s ≤ b s := by
      refine ⟨fun k => if k.1 = k.2 then 1 else 0, fun k => by dsimp; split <;> norm_num,
        (upper _).mpr ?_⟩
      constructor <;> intro k <;> simp
    have obj (x : I × I → ℝ) (nn : ∀ k, 0 ≤ x k) (ok : ∀ s, (A *ᵥ x) s ≤ b s) :
        c ⬝ᵥ x ≤ welfare V := by
      let X : Matrix I I ℝ := fun i j => x (i, j)
      obtain ⟨hr, hc⟩ := (upper _).mp ok
      have ds : X ∈ doublyStochastic ℝ I :=
        mem_doublyStochastic_iff_sum.mpr ⟨fun i j => nn _, hr, hc⟩
      obtain ⟨M, hm⟩ := exists_perm_assignmentValue_le V ds
      simpa [dotProduct, c, Fintype.sum_prod_type, assignmentValue, X]
        using hm.trans (bound V M)
    obtain ⟨x, y, hn, hx, _, hc, eq⟩ :=
      MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality_of_fintype A b c
        feasible ⟨welfare V, obj⟩
    let z (s : I ⊕ I) := y (false, s) - y (true, s)
    have cover (i j) : V i j ≤ z (.inl i) + z (.inr j) := by
      have h := hc (i, j)
      simp [c, Matrix.transpose, Matrix.mulVec, dotProduct, A, E, Fintype.sum_prod_type,
        Fintype.sum_sum_type, ite_mul, Finset.sum_neg_distrib] at h
      dsimp [z]; linarith
    have cost : b ⬝ᵥ y = (∑ i, z (.inl i)) + ∑ j, z (.inr j) := by
      simp [b, dotProduct, z, Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]; ring
    obtain ⟨j₀, _, least⟩ := exists_min_image univ (fun j => z (.inr j)) univ_nonempty
    let u i := z (.inl i) + z (.inr j₀)
    let p j := z (.inr j) - z (.inr j₀)
    have hc' i j : V i j ≤ u i + p j := by dsimp [u, p]; linarith [cover i j]
    refine ⟨u, p, fun i => (pos i j₀).trans (cover i j₀),
      fun j => sub_nonneg.mpr (least j (mem_univ _)),
      hc', le_antisymm (cover_bound hc') ?_⟩
    have cancel : (∑ i, u i) + ∑ j, p j = b ⬝ᵥ y := by
      rw [cost]; simp only [u, p, sum_add_distrib, sum_sub_distrib]; ring
    rw [cancel,← eq]; exact obj x hn hx

private theorem row_sum (V : I → I → ℝ) (i : I) (N : Equiv.Perm I) :
    (∑ k, zeroRow V i k (N k)) = (∑ k, V k (N k)) - V i (N i) := by
  classical
  rw [← sum_erase_add _ (fun k => zeroRow V i k (N k)) (mem_univ i),
    ← sum_erase_add _ (fun k => V k (N k)) (mem_univ i)]
  simp only [zeroRow, ite_true, add_zero, add_sub_cancel_right]
  apply sum_congr rfl; intro k hk; simp [(mem_erase.mp hk).1]

private theorem sum_zero_update [DecidableEq I] (u : I → ℝ) (i : I) :
    (∑ k, Function.update u i 0 k) = (∑ k, u k) - u i := by
  rw [← sum_erase_add _ (Function.update u i 0) (mem_univ i), ← sum_erase_add _ u (mem_univ i)]
  simp only [Function.update_self, add_zero, add_sub_cancel_right]
  apply sum_congr rfl; intro k hk; simp [(mem_erase.mp hk).1]

private theorem row_upper {V : I → I → ℝ} {u p : I → ℝ} {M : Equiv.Perm I} (h : Split V M u p)
    (i : I) : u i ≤ welfare V - welfare (zeroRow V i) := by
  classical
  let r := Function.update u i 0
  have row (k j : I) : zeroRow V i k j ≤ r k + p j := by
    by_cases e : k = i
    · subst k; simpa [r, zeroRow] using h.item j
    · simpa [r, zeroRow, e] using h.cover k j
  have gt := cover_bound row
  have es : (∑ k, r k) = (∑ k, u k) - u i := sum_zero_update u i
  linarith [tight_total h]

-- To attain one buyer's upper bound, reduce its entire row by that bound, clipping at zero.
-- The reduced welfare of each permutation is a maximum of two known expressions. Both the
-- original optimizer and the zero-row optimizer now maximize welfare on the same table.
private theorem attain_one {V : I → I → ℝ} (pos : ∀ k j, 0 ≤ V k j) {M : Equiv.Perm I}
    (hm : (∑ k, V k (M k)) = welfare V) (i : I) :
    ∃ u p, Split V M u p ∧ u i = welfare V - welfare (zeroRow V i) := by
  classical
  let D := welfare (zeroRow V i)
  let d := welfare V - D
  obtain ⟨N, hn⟩ := attained (zeroRow V i)
  change (∑ k, zeroRow V i k (N k)) = D at hn
  have sumN := row_sum V i N
  have d0 : 0 ≤ d := by dsimp [d]; linarith [pos i (N i), bound V N]
  have dm : d ≤ V i (M i) := by
    have a := bound (zeroRow V i) M
    change _ ≤ D at a; rw [row_sum, hm] at a; dsimp [d]; linarith
  let F k j := if k = i then max 0 (V i j - d) else V k j
  have zEq : zeroRow F i = zeroRow V i := by
    funext k j; by_cases e : k = i <;> simp [zeroRow, F, e]
  have sums (L : Equiv.Perm I) : (∑ k, F k (L k)) =
      max (∑ k, zeroRow V i k (L k)) ((∑ k, V k (L k)) - d) := by
    have a := row_sum F i L; rw [zEq, row_sum V] at a
    simp only [F, ite_eq_left rfl] at a
    rw [row_sum V]; rcases le_total (V i (L i)) d with le | le
    · rw [max_eq_left (by linarith)] at a ⊢; linarith
    · rw [max_eq_right (by linarith)] at a ⊢; linarith
  have le (L : Equiv.Perm I) : (∑ k, F k (L k)) ≤ D := by
    rw [sums]; exact max_le (bound _ _) (by dsimp [d]; linarith [bound V L])
  have eqM : (∑ k, F k (M k)) = D := by
    apply le_antisymm (le M); rw [sums, hm]; exact (le_max_right ..).trans' (by dsimp [d]; linarith)
  have eqN : (∑ k, F k (N k)) = D := by
    apply le_antisymm (le N); rw [sums, hn]; exact le_max_left ..
  have wF : welfare F = D := by
    obtain ⟨L, hL⟩ := attained F
    exact le_antisymm (hL ▸ le L) (eqM ▸ bound F M)
  have nilN : F i (N i) = 0 := by
    have eq := row_sum F i N; rw [zEq, hn, eqN] at eq; linarith
  obtain ⟨u, p, up, pp, hc, tot⟩ := exists_cover F (fun k j => by
    dsimp [F]; split <;> first | exact le_max_left .. | exact pos _ _)
  have tightM := on_opt hc tot (eqM.trans wF.symm)
  have ti := on_opt hc tot (eqN.trans wF.symm) i
  have ui : u i = 0 := by rw [nilN] at ti; linarith [up i, pp (N i)]
  let U := Function.update u i d
  refine ⟨U, p, ⟨?_, pp, ?_, ?_⟩, by simp [U, d, D]⟩
  · intro k; by_cases e : k = i <;> simp [U, e, d0, up]
  · intro k j; by_cases e : k = i
    · subst k; have h := hc i j; simp only [F, ite_eq_left rfl, ui, zero_add] at h
      simp only [U, Function.update_self]; linarith [(le_max_right _ _).trans h]
    · simpa [U, F, e] using hc k j
  · intro k; by_cases e : k = i
    · subst k; have h := tightM i
      simp only [F, ite_eq_left rfl, ui, zero_add, max_eq_right (sub_nonneg.mpr dm)] at h
      simp only [U, Function.update_self]; linarith
    · simpa [U, F, e] using tightM k

/-- **Zeroing a buyer's row gives the highest utility and the lowest supporting prices.**
Let $M$ be any maximizing permutation for a finite square nonnegative real table $V$.
Define $u_i$ to be the loss of optimum welfare when row $i$ is zeroed. The price of its
assigned item is $V_{i, M(i)}-u_i$. These vectors support $M$ simultaneously. Compared with
any supporting split of any assignment in the original market, every buyer's utility is
at least as large and every item's price at most as large. The reoptimization is over all
permutations; the assigned item need not be removed together with the buyer.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Theorem 17.2.6, p. 302, equations (17.5)–(17.6),
states the utility and externality-price formulas. The simultaneous attainment proof via
a truncated valuation row is given here. -/
theorem row_marginal_prices {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j) (M : Equiv.Perm I)
    (hm : (∑ i, V i (M i)) = welfare V) :
    let u (i : I) := welfare V - welfare (zeroRow V i)
    let p (j : I) := V (M.symm j) j - u (M.symm j)
    Split V M u p ∧ ∀ (N : Equiv.Perm I) (v q : I → ℝ), Split V N v q → v ≤ u ∧ p ≤ q := by
  intro u p
  choose v q sq gain using attain_one pos hm
  have cap (i k) : v i k ≤ u k := row_upper (sq i) k
  have exactP (j : I) : p j = q (M.symm j) j := by
    have t := (sq (M.symm j)).tight (M.symm j)
    rw [M.apply_symm_apply] at t
    dsimp [p, u]; rw [← gain]; linarith
  refine ⟨⟨fun i => (sq i).buyer i |>.trans (cap i i), fun j => exactP j ▸ (sq _).item j,
    fun i j => ?_, fun i => by simp [p]⟩, ?_⟩
  · rw [exactP]; exact ((sq (M.symm j)).cover i j).trans (add_le_add (cap _ i) le_rfl)
  · intro N v' q' split
    have boundU (i) := row_upper split i
    refine ⟨boundU, fun j => ?_⟩
    have t := on_opt split.cover (tight_total split) hm (M.symm j)
    rw [M.apply_symm_apply] at t; dsimp [p, u]; linarith [boundU (M.symm j)]

/-- **Lowest original prices still support an optimum after zeroing a buyer's row.**
For nonnegative square valuations use the optimal row-marginal split associated to any
original maximizing assignment. Replace buyer $i$'s utility and valuation row by zero,
keeping every other utility and all original prices. This split supports every maximizing
assignment of the modified market. The preserved prices need not be its lowest prices.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Claim 17.2.8, p. 303, identifies the remaining minimum
cover. Here the tightness on each modified optimum is deduced from the welfare formula. -/
theorem support_zero_row [DecidableEq I] {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j)
    (M : Equiv.Perm I) (hm : (∑ k, V k (M k)) = welfare V) (i : I) (N : Equiv.Perm I)
    (hn : (∑ k, zeroRow V i k (N k)) = welfare (zeroRow V i)) :
    let u (k : I) := welfare V - welfare (zeroRow V k)
    let p (j : I) := V (M.symm j) j - u (M.symm j)
    Split (zeroRow V i) N (Function.update u i 0) p := by
  intro u p; have s : Split V M u p := (row_marginal_prices pos M hm).1
  let r := Function.update u i 0
  have hc (k j) : zeroRow V i k j ≤ r k + p j := by
    by_cases e : k = i
    · subst k; simpa [r, zeroRow] using s.item j
    · simpa [r, zeroRow, e] using s.cover k j
  have es : (∑ k, r k) = (∑ k, u k) - u i := sum_zero_update u i
  have eq : welfare (zeroRow V i) = (∑ k, r k) + ∑ j, p j := by
    rw [es]; have key : u i = welfare V - welfare (zeroRow V i) := rfl; linarith [tight_total s]
  refine ⟨fun k => ?_, s.item, hc, on_opt hc eq hn⟩
  by_cases e : k = i <;> simp [Function.update, e, s.buyer]

private theorem weight_swap (V : I → I → ℝ) (M : Equiv.Perm I) :
    (∑ j, Function.swap V j (M.symm j)) = ∑ i, V i (M i) := by
  simpa [Function.swap] using (Equiv.sum_comp M (fun j => V (M.symm j) j)).symm

private theorem welfare_swap (V : I → I → ℝ) : welfare (Function.swap V) = welfare V := by
  apply le_antisymm
  · obtain ⟨M, eq⟩ := attained (Function.swap V)
    rw [← eq]; exact (weight_swap V M.symm).le.trans (bound V _)
  · obtain ⟨M, eq⟩ := attained V
    rw [← eq, ← weight_swap]; exact bound _ _

omit [Fintype I] in
private theorem swap_split {V : I → I → ℝ} {M : Equiv.Perm I} {u p : I → ℝ} (h : Split V M u p) :
    Split (Function.swap V) M.symm p u := by
  refine ⟨h.item, h.buyer, fun j i => (h.cover i j).trans_eq (add_comm ..), fun j => ?_⟩
  simpa [Function.swap, add_comm] using h.tight (M.symm j)

/-- **Zeroing an item's column gives its highest price and the lowest buyer utilities.**
For a finite square nonnegative real table and any maximum-weight assignment $M$, set each
item's price to the loss of optimal welfare when its entire column is replaced by zeros.
The buyer utility on a matched pair is its valuation minus that price. The resulting split
supports $M$, dominates all supporting item prices, and gives each buyer its smallest
supportable utility. Both dominance comparisons include ties and all optimal assignments.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Corollary 17.2.9, p. 304, equations (17.9)–(17.10),
derives these formulas by symmetry. We implement the transpose and welfare comparison here. -/
theorem column_marginal_prices {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j) (M : Equiv.Perm I)
    (hm : (∑ i, V i (M i)) = welfare V) :
    let p (j : I) := welfare V - welfare (zeroCol V j)
    let u (i : I) := V i (M i) - p (M i)
    Split V M u p ∧ ∀ (N : Equiv.Perm I) (v q : I → ℝ), Split V N v q → u ≤ v ∧ q ≤ p := by
  intro p u
  have opt := (weight_swap V M).trans (hm.trans (welfare_swap V).symm)
  obtain ⟨sp, extreme⟩ := row_marginal_prices (V := Function.swap V) (fun j i => pos i j) M.symm opt
  have e (j : I) : welfare (zeroRow (Function.swap V) j) = welfare (zeroCol V j) :=
    (welfare_swap _).symm
  simp only [welfare_swap V, e, Equiv.symm_symm, Function.swap] at sp extreme
  refine ⟨swap_split sp, fun N v q h => ?_⟩
  exact (extreme N.symm q v (swap_split h)).symm

end MathlibExt.GameTheory.Matching.MarginalAssignment
