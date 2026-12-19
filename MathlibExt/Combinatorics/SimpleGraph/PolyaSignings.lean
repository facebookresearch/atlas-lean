/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.LinearAlgebra.Matrix.PermanentCounting
public import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating-cycle tests for determinant signings of bipartite graphs

A column $j$ is matched to row $m(j)$. Signs live on row-column pairs, not on a symmetric
adjacency matrix. Entries outside the bipartite relation do not matter.
-/
namespace SimpleGraph.Polya
open Equiv Equiv.Perm Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Supported matching permutations.** A permutation $m$ is admissible when every column
$j$ can use row $m(j)$. These are precisely the perfect matchings of the bipartite board.

Source: Vazirani and Yannakakis, [*Pfaffian orientations, 0-1 permanents, and even cycles in directed graphs*, §2, pp. 182–183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4). -/
@[expose] public def matchings (B : I → I → Prop) [DecidableRel B] : Finset (Perm I) :=
  univ.filter fun m => ∀ j, B (m j) j

/-- **Bipartite edge-weight table.** Place the given weights on the edges between the row
and column classes, and zero elsewhere.

Source: Vazirani and Yannakakis, [§2, pp. 181–182](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4), for the biadjacency convention. -/
@[expose] public def table {R : Type*} [Zero R] (B : I → I → Prop) [DecidableRel B]
    (w : I → I → R) : Matrix I I R := of fun i j => if B i j then w i j else 0

/-- **Sign of a matching term.** Multiply the permutation sign by the edge signs on the
perfect matching. The result is an integer unit, including for the empty permutation.

Source: Vazirani and Yannakakis, [§2, proof of Lemma 2.3, p. 183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5). -/
@[expose] public def term (s : I → I → ℤˣ) (m : Perm I) : ℤˣ := sign m * ∏ j, s (m j) j

variable (B : I → I → Prop) [DecidableRel B] (s : I → I → ℤˣ)
private lemma mem_match (m : Perm I) : m ∈ matchings B ↔ ∀ j, B (m j) j := by simp [matchings]
private lemma prod_table {R : Type*} [CommSemiring R] (w : I → I → R) (m : Perm I) :
    (∏ j, table B w (m j) j) = if m ∈ matchings B then ∏ j, w (m j) j else 0 := by
  classical
  by_cases h : m ∈ matchings B
  · simp [table, h, (mem_match B m).mp h]
  · obtain ⟨j, miss⟩ := Classical.not_forall.mp ((mem_match B m).not.mp h)
    rw [ite_eq_right_iff.mpr (fun ok => (h ok).elim)]
    exact prod_eq_zero (mem_univ j) (by simp [table, miss])

private lemma signed_sum {R : Type*} [CommRing R] (w : I → I → R) :
    (table B (fun i j => ((s i j : ℤ) : R) * w i j)).det =
      ∑ m ∈ matchings B, ((term s m : ℤ) : R) * (∏ j, w (m j) j) := by
  classical
  rw [Matrix.det_apply', ← sum_filter_add_sum_filter_not univ (fun m => m ∈ matchings B)]
  have eq : univ.filter (fun m => m ∈ matchings B) = matchings B := by ext; simp
  rw [eq]; have zero : (∑ m ∈ univ.filter (fun m => m ∉ matchings B),
      ((sign m : ℤ) : R)*∏ j, table B (fun i j => ((s i j : ℤ) : R) * w i j) (m j) j) = 0 := by
    apply sum_eq_zero; intro m hm; simp [prod_table, (mem_filter.mp hm).2]
  rw [zero, add_zero]; apply sum_congr rfl; intro m hm
  simp only [prod_table, hm, ↓reduceIte, prod_mul_distrib]; simp [term, Int.cast_prod, mul_assoc]

private lemma per_sum {R : Type*} [CommSemiring R] (w : I → I → R) :
    (table B w).permanent = ∑ m ∈ matchings B, ∏ j, w (m j) j := by
  classical
  rw [Matrix.permanent]; simp_rw [prod_table]; rw [← sum_filter]
  have eq : univ.filter (fun m => m ∈ matchings B) = matchings B := by ext; simp
  rw [eq]

/-- **Exact determinant cancellation deficit.** Fix a reference sign $d\in\{1,-1\}$.
Relative to the number of perfect matchings, the determinant multiplied by $d$ loses exactly
two for each matching whose term has the opposite sign. This includes boards with no perfect
matching, when both sides are zero.

Source: Vazirani and Yannakakis, [§2, Lemmas 2.2–2.3, pp. 182–183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4), for determinant cancellation in Pólya's scheme. The exact deficit of
two per opposite-sign matching is not stated there and is proved here. -/
public theorem deficit (d : ℤˣ) :
    (d : ℤ) * (table B (fun i j => (s i j : ℤ))).det =
      ((matchings B).card : ℤ) - 2 * ((matchings B).filter (fun m => term s m ≠ d)).card := by
  classical
  have det := signed_sum B s (fun _ _ => (1 : ℤ))
  simp only [Int.cast_id, mul_one, prod_const_one] at det
  rw [det, mul_sum]; have each (m : Perm I) : (d : ℤ) * (term s m : ℤ) =
      1 - 2 * (if term s m ≠ d then 1 else 0) := by
    rcases Int.units_eq_one_or d with rfl | rfl <;>
      rcases Int.units_eq_one_or (term s m) with h | h <;> simp [h]
  simp_rw [each]; rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

/-- **Matching-term criterion for a fixed signing.** The signed determinant equals $d$ times
the unsigned permanent exactly when every supported matching has sign $d$. No existence
of a matching is assumed.

Source: Vazirani and Yannakakis, [§2, proof of Lemma 2.3, p. 183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5). -/
public theorem det_iff (d : ℤˣ) : (table B (fun i j => (s i j : ℤ))).det =
    (d : ℤ) * (table B (fun _ _ => (1 : ℤ))).permanent ↔ ∀ m ∈ matchings B, term s m = d := by
  classical
  have cnt : (table B (fun _ _ => (1 : ℤ))).permanent = ((matchings B).card : ℤ) :=
    MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card B
  rw [cnt]; have gap := deficit B s d
  have z : ((matchings B).filter (fun m => term s m ≠ d)).card = 0 ↔
      ∀ m ∈ matchings B, term s m = d := by simp
  rw [← z]; rcases Int.units_eq_one_or d with hd | hd <;> rw [hd] at gap ⊢ <;>
    simp only [Units.val_one, Units.val_neg, one_mul, neg_one_mul] at gap ⊢ <;> omega

/-- **Weighted determinant from a coherent signing.** If the unit-weight matching terms have
one sign, the same signing evaluates the full weighted matching partition function over any
commutative ring. Edge weights may be zero or negative.

Source: Vazirani and Yannakakis, [§2, pp. 182–183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4), for matching terms, and Robertson, Seymour and Thomas, [§1, p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), for the weighted extension to nonnegative entries. The identity over an arbitrary commutative ring
is not stated there and is proved here, termwise. -/
public theorem weighted {R : Type*} [CommRing R] (w : I → I → R) (d : ℤˣ)
    (h : ∀ m ∈ matchings B, term s m = d) : (table B (fun i j => ((s i j : ℤ) : R) * w i j)).det =
      ((d : ℤ) : R) * (table B w).permanent := by
  rw [signed_sum, per_sum, mul_sum]; exact sum_congr rfl fun m hm => by rw [h m hm]

/-- **Sign product on an alternating exchange.** For a column cycle $c$ relative to a
matching $m$, multiply the signs on its two alternating edge sets: the old pairs $(m(j),j)$
and the new pairs $(m(c(j)),j)$, for moved columns only. Fixed columns contribute no edges.

Source: Vazirani and Yannakakis, [§2, Lemmas 2.2–2.3, pp. 182–183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4), for cycle contributions to the signed expansion. -/
@[expose] public def cycleProduct (m c : Perm I) : ℤˣ :=
  ∏ j ∈ c.support, s (m j) j * s (m (c j)) j

private lemma product_all (m c : Perm I) : cycleProduct s m c =
    ∏ j, s (m j) j * s (m (c j)) j := by
  apply prod_subset (subset_univ _); intro j _ hj
  rw [notMem_support.mp hj, Int.units_mul_self]
private lemma unit_pair (a b : ℤˣ) : a * b = 1 ↔ a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> decide
private lemma term_pair (m c : Perm I) :
    term s (m * c) * term s m = sign c * cycleProduct s m c := by
  rw [product_all, prod_mul_distrib]; unfold term; rw [map_mul]; simp only [mul_apply]
  calc _ = sign c * ((∏ j, s (m j) j) * (∏ j, s (m (c j)) j)) * (sign m * sign m) := by ac_rfl
       _ = _ := by rw [Int.units_mul_self, mul_one]
private lemma exchange (m c : Perm I) :
    term s (m * c) = term s m ↔ cycleProduct s m c = sign c := by
  rw [← unit_pair, term_pair, unit_pair, eq_comm]
private lemma fact_sign {c : Perm I} (cyc : c.IsCycle) :
    sign c = (-1 : ℤˣ) ^ (c.support.card - 1) := by
  have n := cyc.two_le_card_support
  rw [cyc.sign, show c.support.card = (c.support.card - 1) + 1 by omega]; simp [pow_succ]

omit [DecidableEq I] [Fintype I] in
private lemma pieces {c d : Perm I} (dis : c.Disjoint d) (j : I) :
    (c j = j ∧ (c * d) j = d j) ∨ (d j = j ∧ (c * d) j = c j) := by
  rcases dis j with h | h
  · exact Or.inl ⟨h, by rw [dis.commute.eq, mul_apply, h]⟩
  · exact Or.inr ⟨h, by rw [mul_apply, h]⟩
private lemma product_disjoint (m c d : Perm I) (hd : c.Disjoint d) :
    cycleProduct s m (c * d) = cycleProduct s m c * cycleProduct s m d := by
  simp_rw [product_all]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro j _
  rcases pieces hd j with ⟨h, k⟩ | ⟨h, k⟩ <;> simp only [k, h, Int.units_mul_self, one_mul, mul_one]

/-- **Testing cycles against one perfect matching suffices.** Given any supported reference
matching $m$, its signed determinant term fixes the overall sign. The determinant attains
that signed permanent iff each single-cycle exchange available from $m$ has edge sign product
$(-1)^{k-1}$, where $k$ is the number of moved columns and the bipartite cycle has length $2k$.

Source: Vazirani and Yannakakis, [§2, proof of Lemma 2.3, p. 183; §3, p. 184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5), for the fixed-matching cycle test. -/
public theorem fixed_matching (m : Perm I) (hm : m ∈ matchings B) :
    (table B (fun i j => (s i j : ℤ))).det =
      (term s m : ℤ) * (table B (fun _ _ => (1 : ℤ))).permanent ↔
      ∀ c : Perm I, c.IsCycle → m * c ∈ matchings B →
        cycleProduct s m c = (-1 : ℤˣ) ^ (c.support.card - 1) := by
  rw [det_iff]; constructor
  · intro h c cyc hc; rw [← fact_sign cyc, ← exchange]; exact h _ hc
  · intro localTest n hn
    have all (c : Perm I) : m * c ∈ matchings B → cycleProduct s m c = sign c := by
      induction c using Equiv.Perm.cycle_induction_on with
      | base_one => intro _; simp [cycleProduct]
      | base_cycles c cyc => intro h; rw [localTest c cyc h, fact_sign cyc]
      | induction_disjoint c d hd _ ihc ihd =>
        intro ok; have pick := (mem_match B _).mp ok; have old := (mem_match B _).mp hm
        have hc : m * c ∈ matchings B := by
          apply (mem_match B _).mpr; intro j; change B (m (c j)) j
          rcases pieces hd j with ⟨eq, _⟩ | ⟨_, eq⟩
          · simpa only [eq] using old j
          · rw [← eq]; exact pick j
        have hh : m * d ∈ matchings B := by
          apply (mem_match B _).mpr; intro j; change B (m (d j)) j
          rcases pieces hd j with ⟨_, eq⟩ | ⟨eq, _⟩
          · rw [← eq]; exact pick j
          · simpa only [eq] using old j
        rw [product_disjoint _ _ _ _ hd, ihc hc, ihd hh, map_mul]
    let c := m⁻¹ * n; have eq : m * c = n := by simp [c]
    exact eq ▸ (exchange s m c).mpr (all c (eq.symm ▸ hn))

/-- **Central alternating polygon.** A one-cycle column permutation gives a simple $2k$-edge
polygon by alternating the row assignments $m$ and $m\circ c$ on its support. Both alternating
sets must be edges. After deleting these columns and their corresponding rows, the remaining
board must have a perfect matching: the residual permutation acts only on the untouched columns,
with row labels identified by $m$. No requirement is made on the entries $m(j),j$ outside the cycle.

Source: Vazirani and Yannakakis, [§3, pp. 183–184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5), for good cycles; Robertson, Seymour and Thomas, [§1, p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), for central circuits of the bipartite support. -/
@[expose] public def Central (m c : Perm I) : Prop := c.IsCycle ∧
  (∀ j ∈ c.support, B (m j) j ∧ B (m (c j)) j) ∧
  ∃ q : Perm {j // j ∉ c.support}, ∀ j, B (m (q j).val) j.val

private lemma complete_cycle {m c : Perm I} (h : Central B m c) :
    ∃ n ∈ matchings B, n * c ∈ matchings B ∧ ∀ j ∈ c.support, n j = m j := by
  classical
  obtain ⟨_, edge, q, hq⟩ := h
  let n := m * q.ofSubtype
  have agree (j) (hj : j ∈ c.support) : n j = m j := by
    simp [n, Perm.ofSubtype_apply_of_not_mem, hj]
  have ok : n ∈ matchings B := by
    apply (mem_match B _).mpr; intro j; by_cases hj : j ∈ c.support
    · rw [agree j hj]; exact (edge j hj).1
    · change B (m (q.ofSubtype j)) j; rw [Perm.ofSubtype_apply_of_mem]; exact hq ⟨j, hj⟩
  refine ⟨n, ok, (mem_match B _).mpr ?_, agree⟩; intro j; rw [Perm.mul_apply]
  by_cases hj : j ∈ c.support
  · rw [agree _ (apply_mem_support.mpr hj)]; exact (edge j hj).2
  · rw [notMem_support.mp hj]; exact (mem_match B _).mp ok j
private lemma central_of_exchange {m c : Perm I} (hm : m ∈ matchings B) (cyc : c.IsCycle)
    (h : m * c ∈ matchings B) : Central B m c :=
  ⟨cyc, fun j _ => ⟨(mem_match B _).mp hm j, (mem_match B _).mp h j⟩,
    1, fun j => (mem_match B _).mp hm j⟩

/-- **Pólya's criterion with the complement-matching condition.** The absolute determinant of
this signing equals the permanent of the unsigned biadjacency matrix exactly when each central
alternating $2k$-cycle has product $(-1)^{k-1}$. Noncentral cycles impose no condition. If
there is no perfect matching, both counts vanish and there are no central alternating cycles.

Source: Vazirani and Yannakakis, [§2, Lemmas 2.2–2.3, pp. 182–183 and §3, pp. 183–184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4); Robertson, Seymour and Thomas, [§1, (1.1), p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), crediting Vazirani and Yannakakis for the existence equivalence. The criterion for a fixed signing, with either overall sign, is derived here from those
arguments. -/
public theorem polya :
    |(table B (fun i j => (s i j : ℤ))).det| = (table B (fun _ _ => (1 : ℤ))).permanent ↔
    ∀ m c, Central B m c → cycleProduct s m c = (-1 : ℤˣ) ^ (c.support.card - 1) := by
  classical
  let D := (table B (fun i j => (s i j : ℤ))).det
  let P := (table B (fun _ _ => (1 : ℤ))).permanent
  have pos : 0 ≤ P := by
    rw [show P = ((matchings B).card : ℤ) from
      MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card B]
    positivity
  constructor
  · intro eq m c hc; change |D|=P at eq
    obtain ⟨d, hd⟩ : ∃ d : ℤˣ, D = (d : ℤ) * P := by
      rcases le_total 0 D with h | h
      · exact ⟨1, by simpa [abs_of_nonneg h] using eq⟩
      · exact ⟨-1, by rw [abs_of_nonpos h] at eq; simp; omega⟩
    obtain ⟨n, hn, hnc, agree⟩ := complete_cycle B hc
    have common := (det_iff B s d).mp hd
    have ex := (exchange s n c).mp ((common _ hnc).trans (common _ hn).symm)
    rw [← fact_sign hc.1, ← ex]; apply prod_congr rfl; intro j hj
    rw [agree j hj, agree (c j) (apply_mem_support.mpr hj)]
  · intro all; by_cases h : (matchings B).Nonempty
    · obtain ⟨m, hm⟩ := h
      have eq := (fixed_matching B s m hm).mpr
        (fun c cyc h => all m c (central_of_exchange B hm cyc h))
      rw [eq, abs_mul, abs_of_nonneg pos]
      rcases Int.units_eq_one_or (term s m) with a | a <;> simp [a, P]
    · have zero := Finset.not_nonempty_iff_eq_empty.mp h
      have eq := (det_iff B s 1).mpr (by simp [zero])
      rw [eq]; simpa only [Units.val_one, one_mul] using abs_of_nonneg pos

/-- **Rows of the binary cycle test.** For a fixed perfect matching $m$, take those single
nontrivial column cycles whose exchange against $m$ is again a perfect matching.

Source: Vazirani and Yannakakis, [§3, Theorem 3.1 and proof, p. 184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6), for one binary equation per alternating cycle. -/
public abbrev Exchanges (m : Perm I) := {c : Perm I // c.IsCycle ∧ m * c ∈ matchings B}

/-- **Binary alternating-cycle incidence matrix.** Each row marks the two alternating edge
sets of its cycle, one bit per row-column pair. The coordinates outside the bipartite support
have coefficient zero in every row when $m$ is a perfect matching.

Source: Vazirani and Yannakakis, [§3, proof of Theorem 3.1, p. 184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6). -/
@[expose] public def equations (m : Perm I) : Matrix (Exchanges B m) (I × I) (ZMod 2) :=
  of fun c => ∑ j ∈ c.val.support, (Pi.single (m j, j) 1 + Pi.single (m (c.val j), j) 1)

/-- **Required cycle parities.** A row whose exchange moves $k$ columns requires the sum of
its negative-edge bits to equal $k-1$ modulo two. This includes both lengths modulo four.

Source: Vazirani and Yannakakis, [§2, proof of Lemma 2.3, p. 183; §3, p. 184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5). -/
@[expose] public def parity (m : Perm I) (c : Exchanges B m) : ZMod 2 :=
  ((c.val.support.card - 1 : ℕ) : ZMod 2)

private def bitSign (x : ZMod 2) : ℤˣ := if x = 0 then 1 else -1
private lemma bit_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  fin_cases x <;> fin_cases y <;> decide
private lemma bit_inj : Function.Injective bitSign := by
  intro x y eq; fin_cases x <;> fin_cases y <;> first | rfl | contradiction
private lemma bit_nat (n : ℕ) : bitSign (n : ZMod 2) = (-1 : ℤˣ) ^ n := by
  induction n with | zero => rfl | succ n ih => rw [Nat.cast_succ, bit_add, ih, pow_succ]; rfl
private lemma bit_sum {K : Type*} (a : Finset K) (f : K → ZMod 2) :
    bitSign (∑ i ∈ a, f i) = ∏ i ∈ a, bitSign (f i) := by
  classical
  induction a using Finset.induction_on with
  | empty => rfl
  | insert i a hi ih => rw [sum_insert hi, prod_insert hi, bit_add, ih]

/-- **Encoding negative edges by bits.** A zero bit denotes the positive unit, a one bit
the negative unit. The bit coordinates are ordered pairs (row, column).

Source: Vazirani and Yannakakis, [§3, p. 184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6), for the binary encoding of orientation choices. -/
@[expose] public def signing (x : I × I → ZMod 2) (i j : I) : ℤˣ := if x (i, j) = 0 then 1 else -1

/-- **Binary certificate for a supplied signing.** A bit assignment solves the cycle system
if and only if the signed determinant equals the permanent times the reference matching's term.
Thus a solution checks the entire weighted identity too, by the matching-term criterion.

Source: Vazirani and Yannakakis, [§2, Lemma 2.3 and §3, proof of Theorem 3.1, pp. 183–184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6). -/
public theorem binary_test (m : Perm I) (hm : m ∈ matchings B) (x : I × I → ZMod 2) :
    equations B m *ᵥ x = parity B m ↔
      (table B (fun i j => (signing x i j : ℤ))).det =
        (term (signing x) m : ℤ) * (table B (fun _ _ => (1 : ℤ))).permanent := by
  rw [fixed_matching B (signing x) m hm]
  have row (c : Exchanges B m) :
      bitSign ((equations B m *ᵥ x) c) = cycleProduct (signing x) m c.val := by
    change bitSign ((∑ j ∈ c.val.support, (Pi.single (m j, j) 1 +
      Pi.single (m (c.val j), j) 1)) ⬝ᵥ x) = _
    simp only [sum_dotProduct, add_dotProduct, single_one_dotProduct, bit_sum, bit_add]; rfl
  constructor
  · intro eq c cyc ok; let r : Exchanges B m := ⟨c, cyc, ok⟩
    rw [← row r, eq]; exact bit_nat _
  · intro all; funext c; apply bit_inj; rw [row, all _ c.prop.1 c.prop.2]; exact (bit_nat _).symm

private lemma dual_alternative {A E : Type*} [Fintype A] [Fintype E]
    (M : Matrix A E (ZMod 2)) (b : A → ZMod 2) :
    (¬∃ x, M *ᵥ x = b) ↔ ∃ y : A → ZMod 2, y ᵥ* M = 0 ∧ y ⬝ᵥ b = 1 := by
  classical
  constructor
  · intro no
    have notin : b ∉ LinearMap.range M.mulVecLin := no
    obtain ⟨f, nz, ker⟩ := Submodule.exists_le_ker_of_notMem
      (p := LinearMap.range M.mulVecLin) (v := b) notin
    let y (i : A) := f (Pi.single i 1)
    have eval (v : A → ZMod 2) : y ⬝ᵥ v = f v := by
      have ex : v = ∑ i, v i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
      conv_rhs => rw [ex, map_sum]; simp only [map_smul, smul_eq_mul]
      exact sum_congr rfl fun i _ => mul_comm _ _
    have one : f b = 1 := by
      have alt : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact alt _ nz
    refine ⟨y, ?_, (eval b).trans one⟩; funext e
    have zero : f (M *ᵥ Pi.single e 1) = 0 := ker ⟨_, rfl⟩
    rw [← eval, dotProduct_mulVec, dotProduct_single_one] at zero; exact zero
  · rintro ⟨y, hy, hb⟩ ⟨x, rfl⟩; rw [dotProduct_mulVec, hy, zero_dotProduct] at hb
    exact zero_ne_one hb

open Classical in
/-- **Certificate that no signing exists.** For a supported matching $m$, no signing can
achieve the permanent up to sign iff a binary collection of its alternating cycles covers
every edge evenly but has odd total required parity. The left product checks edge counts;
the dot product checks parity. This criterion promises no polynomial-size enumeration.

Source: Vazirani and Yannakakis, [§3, proof of Theorem 3.1 and Corollary 3.2, pp. 184–185](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6), for binary consistency and inconsistency certificates. -/
public theorem obstruction (m : Perm I) (hm : m ∈ matchings B) :
    (¬∃ s : I → I → ℤˣ, |(table B (fun i j => (s i j : ℤ))).det| =
        (table B (fun _ _ => (1 : ℤ))).permanent) ↔
      ∃ y : Exchanges B m → ZMod 2, y ᵥ* equations B m = 0 ∧ y ⬝ᵥ parity B m = 1 := by
  rw [← dual_alternative]; apply not_congr; constructor
  · rintro ⟨s, valid⟩; let x (e : I × I) : ZMod 2 := if s e.1 e.2 = 1 then 0 else 1
    have enc : signing x = s := by
      funext i j; rcases Int.units_eq_one_or (s i j) with eq | eq <;> simp [signing, x, eq]
    refine ⟨x, (binary_test B m hm x).mpr ?_⟩; rw [enc, fixed_matching B s m hm]
    exact fun c hc ok => (polya B s).mp valid m c (central_of_exchange B hm hc ok)
  · rintro ⟨x, eq⟩; refine ⟨signing x, ?_⟩; have good := (binary_test B m hm x).mp eq
    have common := (det_iff B (signing x) _).mp good
    apply (polya B (signing x)).mpr; intro n c hc
    obtain ⟨p, hp, hpc, agree⟩ := complete_cycle B hc
    have val := (exchange (signing x) p c).mp ((common _ hpc).trans (common _ hp).symm)
    rw [← fact_sign hc.1, ← val]; apply prod_congr rfl; intro j hj
    rw [agree j hj, agree (c j) (apply_mem_support.mpr hj)]

/-- **Gauge change at row and column vertices.** Multiplying all edge signs incident to any
row or column by its vertex sign multiplies *every* perfect-matching term by the same unit.
Thus the test up to an overall sign is independent of those choices.

Source: Vazirani and Yannakakis, [§2, proof of Theorem 2.1, p. 182](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4), which normalizes the signs on a reference matching.
The general row and column switching statement is proved here. -/
public theorem switch_term (r t : I → ℤˣ) (m : Perm I) :
    term (fun i j => r i * s i j * t j) m = ((∏ i, r i) * (∏ j, t j)) * term s m := by
  unfold term; simp only [prod_mul_distrib]; rw [Equiv.prod_comp m r]; ac_rfl

private lemma even_pow (s : ℤˣ) {n : ℕ} (h : Even n) : s ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h; rw [pow_add, Int.units_mul_self]

/-- **An even-cover obstruction from perfect matchings.** Take an even-sized family of
supported matchings. If each row-column edge occurs evenly often but the product of the
permutation signs is negative, no choice of edge signs can attain the permanent up to sign.
The family may contain repetitions. This certificate uses only matchings, without selecting
a reference matching or enumerating candidate signings.

Source: Vazirani and Yannakakis, [§3, Theorem 3.1 and Corollary 3.2, pp. 184–185](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=6), for parity obstruction certificates. This version, which multiplies matching terms instead of
cycle equations, is not stated there and is proved here. -/
public theorem even_cover {K : Type*} [Fintype K] (family : K → Perm I)
    (fit : ∀ k, family k ∈ matchings B) (size : Even (Fintype.card K))
    (even : ∀ i j, Even ((univ.filter fun k => family k j = i).card))
    (odd : (∏ k, sign (family k)) = -1) :
    |(table B (fun i j => (s i j : ℤ))).det| ≠ (table B (fun _ _ => (1 : ℤ))).permanent := by
  classical
  intro claim
  have one (j : I) : (∏ k, s (family k j) j) = 1 := by
    rw [← prod_fiberwise' univ (fun k => family k j) (fun i => s i j)]
    apply prod_eq_one; intro i _; rw [prod_const]; exact even_pow _ (even i j)
  have neg : (∏ k, term s (family k)) = -1 := by
    simp only [term, prod_mul_distrib, odd]; rw [prod_comm (f := fun k j => s (family k j) j)]
    simp [one]
  have non : Nonempty K := by by_contra! empty; let : IsEmpty K := empty; simp at odd
  let m := family (Classical.choice non)
  have ok := (fixed_matching B s m (fit _)).mpr
    (fun c cyc hc => (polya B s).mp claim m c (central_of_exchange B (fit _) cyc hc))
  have all := (det_iff B s _).mp ok
  have eq : (∏ k, term s (family k)) = (term s m) ^ (Fintype.card K) := by
    simp_rw [fun k => all (family k) (fit k)]; simp
  rw [even_pow _ size, neg] at eq; exact (by decide : (-1 : ℤˣ) ≠ 1) eq

/-- **Positive weights detect the very same cycles.** If the supplied real weights are
positive on the graph's edges, attaining the permanent with a specified overall sign is
equivalent to that sign on every perfect matching. Strict positivity is required only on
edges; a zero edge weight could hide a cancellation.

Source: Robertson, Seymour and Thomas, [§1, p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), discussing the weighted extension; the matching sign test is given in Vazirani and Yannakakis, [§2, p. 183](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5).
The statement for strictly positive real weights is proved here. -/
public theorem positive_iff (w : I → I → ℝ) (hw : ∀ i j, B i j → 0 < w i j) (d : ℤˣ) :
    (table B (fun i j => ((s i j : ℤ) : ℝ) * w i j)).det = ((d : ℤ) : ℝ) * (table B w).permanent ↔
      ∀ m ∈ matchings B, term s m = d := by
  refine ⟨?_, weighted B s w d⟩
  rw [signed_sum, per_sum, mul_sum]; intro equal m hm
  let mass (n : Perm I) := ∏ j, w (n j) j
  have pm (n) (hn : n ∈ matchings B) : 0 < mass n :=
    prod_pos fun j _ => hw _ _ ((mem_match B n).mp hn j)
  let cost (n : Perm I) :=
    ((d : ℤ) : ℝ) * ((((d : ℤ) : ℝ) * mass n) - ((term s n : ℤ) : ℝ) * mass n)
  have total : ∑ n ∈ matchings B, cost n = 0 := by
    change (∑ n ∈ matchings B, ((d : ℤ) : ℝ) * ((((d : ℤ) : ℝ) * mass n) -
      ((term s n : ℤ) : ℝ) * mass n)) = 0
    rw [← mul_sum, sum_sub_distrib]
    change (∑ n ∈ matchings B, ((term s n : ℤ) : ℝ) * mass n) = _ at equal
    rw [equal]; simp [mass]
  have nn (n) (hn : n ∈ matchings B) : 0 ≤ cost n := by
    have pos := pm n hn; dsimp only [cost]; rcases Int.units_eq_one_or d with hd | hd <;>
      rcases Int.units_eq_one_or (term s n) with h | h <;> rw [hd, h] <;> norm_num <;> linarith
  have z := (sum_eq_zero_iff_of_nonneg nn).mp total m hm; have pos := pm m hm
  dsimp only [cost] at z; rcases Int.units_eq_one_or d with hd | hd <;>
    rcases Int.units_eq_one_or (term s m) with h | h <;> rw [hd, h] at z ⊢ <;>
      norm_num at z ⊢ <;> linarith

/-- **Forward edges on a central alternating circuit.** Orient a positive edge from column
to row and a negative edge from row to column. Traverse the old matching edges column-to-row
and the new edges row-to-column. At each moved column count a positive old edge and a negative
new edge. This counts forward edges without choosing a starting vertex.

Source: Vazirani and Yannakakis, [§3, pp. 183–184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5), for odd orientation on good cycles. -/
@[expose] public def forwardCount (m c : Perm I) : ℕ := ∑ j ∈ c.support,
  ((if s (m j) j = 1 then 1 else 0) + (if s (m (c j)) j = -1 then 1 else 0))

private lemma forward_odd (m c : Perm I) (hc : c.IsCycle) : Odd (forwardCount s m c) ↔
    cycleProduct s m c = (-1 : ℤˣ) ^ (c.support.card - 1) := by
  have each (a b : ℤˣ) :
      (-1 : ℤˣ) ^ ((if a = 1 then 1 else 0) + (if b = -1 then 1 else 0) : ℕ) = (-1) * (a * b) := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide
  have val : (-1 : ℤˣ) ^ (forwardCount s m c) = (-1) ^ c.support.card * cycleProduct s m c := by
    unfold forwardCount cycleProduct
    rw [← prod_pow_eq_pow_sum c.support _ (-1 : ℤˣ)]
    simp_rw [each]; rw [prod_mul_distrib, prod_const]
  have conv : Odd (forwardCount s m c) ↔ (-1 : ℤˣ) ^ (forwardCount s m c) = -1 := by
    rw [← neg_one_pow_eq_neg_one_iff_odd (R := ℤ) (by decide)]
    exact ⟨fun h => Units.ext (by simpa using h),
      fun h => by
        simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
          (congrArg (fun u : ℤˣ => (u : ℤ)) h)⟩
  rw [conv, val, ← fact_sign hc, hc.sign]
  let t := (-1 : ℤˣ) ^ c.support.card; let z := cycleProduct s m c
  change t * z = -1 ↔ z = -t
  rcases Int.units_eq_one_or t with h | h <;> rw [h] <;> simp [eq_comm]

/-- **Odd orientation criterion for the given bipartite signing.** The absolute determinant
counts perfect matchings iff every central alternating circuit is oddly oriented. The two
ways round the circuit give the same parity because its length is even.

Source: Vazirani and Yannakakis, [§3, pp. 183–184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=5); Robertson, Seymour and Thomas, [§1, (1.1), p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), for the bipartite Pólya–Pfaffian correspondence. -/
public theorem odd_orientation :
    |(table B (fun i j => (s i j : ℤ))).det| =
      (table B (fun _ _ => (1 : ℤ))).permanent ↔
    ∀ m c, Central B m c → Odd (forwardCount s m c) := by
  rw [polya]; exact ⟨fun h m c cen => (forward_odd s m c cen.1).mpr (h m c cen),
    fun h m c cen => (forward_odd s m c cen.1).mp (h m c cen)⟩

open Classical in
/-- **Checking centrality after deletion.** A proposed alternating polygon is central exactly
when its two alternating edge sets exist, its column exchange is a single cycle, and the 0–1
permanent of the board left after deleting its rows and columns is positive. The empty
complement contributes one.

Source: Robertson, Seymour and Thomas, [§1, p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), for centrality by deletion. The test by the 0–1 permanent of the residual board is
proved here. -/
public theorem central_iff_residual (m c : Perm I) : Central B m c ↔ c.IsCycle ∧
    (∀ j ∈ c.support, B (m j) j ∧ B (m (c j)) j) ∧
    0 < (Matrix.of fun (i j : {x // x ∉ c.support}) =>
      if B (m i.val) j.val then (1 : ℕ) else 0).permanent := by
  unfold Central
  rw [MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card
    (fun (i j : {x // x ∉ c.support}) => B (m i.val) j.val)]
  simp [Finset.card_pos, Finset.Nonempty]

/-- **Existence with the positive determinant convention.** Some signing produces the
permanent itself, not its negative, if and only if some signing oddly orients every central
alternating polygon. When the common sign is negative one row switch changes all terms at
once; the empty board needs no switch.

Source: Robertson, Seymour and Thomas, [§1, (1.1), p. 930](https://arxiv.org/pdf/math/9911268v1#page=2), attributing the equivalence to Vazirani and Yannakakis, [§§2–3, pp. 182–184](https://ics.uci.edu/~vazirani/VY-Pfaff.pdf#page=4). -/
public theorem exists_positive :
    (∃ s : I → I → ℤˣ, (table B (fun i j => (s i j : ℤ))).det =
      (table B (fun _ _ => (1 : ℤ))).permanent) ↔
    ∃ s : I → I → ℤˣ, ∀ m c, Central B m c → Odd (forwardCount s m c) := by
  classical
  let P := (table B (fun _ _ => (1 : ℤ))).permanent
  have pos : 0 ≤ P := by
    rw [show P = ((matchings B).card : ℤ) from
      MathlibExt.LinearAlgebra.Matrix.PermanentCounting.permanent_boole_eq_card B]
    positivity
  constructor
  · rintro ⟨s, eq⟩; refine ⟨s, (odd_orientation B s).mp ?_⟩; rw [eq]; exact abs_of_nonneg pos
  · rintro ⟨s, h⟩; have eq := (odd_orientation B s).mpr h
    let D := (table B (fun i j => (s i j : ℤ))).det
    change |D| = P at eq
    rcases le_total 0 D with le | le
    · exact ⟨s, (abs_of_nonneg le).symm.trans eq⟩
    obtain empty | non := isEmpty_or_nonempty I
    · have := empty
      exact ⟨s, by rw [Matrix.det_isEmpty,
        Matrix.permanent_eq_one_of_card_eq_zero (n := I) (Fintype.card_eq_zero)]⟩
    obtain ⟨i⟩ := non; let r (k : I) : ℤˣ := if k = i then -1 else 1
    let a (k j : I) := r k * s k j * (1 : ℤˣ)
    have all := (det_iff B s (-1)).mp
      (show D = ((-1 : ℤˣ) : ℤ) * P by rw [abs_of_nonpos le] at eq; simp; omega)
    refine ⟨a, ?_⟩
    suffices posDet : (table B (fun i j => (a i j : ℤ))).det = ((1 : ℤˣ) : ℤ) * P by
      simpa using posDet
    apply (det_iff B a 1).mpr; intro m hm
    rw [show term a m = _ from switch_term s r (fun _ => 1) m, all _ hm]
    simp [r, Finset.prod_ite_eq']

end SimpleGraph.Polya
