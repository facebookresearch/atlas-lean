/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import MathlibExt.Combinatorics.Additive.WeightedCubePebbling
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Powerset

/-!
# Operational weighted pebbling on a hypercube

A pebble records its vertex in a multiset. A move has to exhibit the whole batch it consumes,
so a distribution with too few pebbles at the source cannot move. The cube payload bound is
used with actual starting distributions as payloads and legal reachability as admissibility.
-/

namespace SimpleGraph.CubePebbling

open MetaMathlibExt.WeightedCubePebbling Finset Function Relation

variable {I : Type*} [DecidableEq I] (k : I → ℕ) (t : I → Bool)

/-- **Legal target-directed move on a weighted cube.** In coordinate $i$, replace $k_i$
pebbles at a vertex disagreeing with the target by one pebble at the neighbor agreeing
there. All other pebbles are retained. Vertices are Boolean functions on the coordinate set.

Source: F. R. K. Chung, *Pebbling in hypercubes*, [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3),
where the target is the zero corner. Relabeling the bits permits an arbitrary target. -/
@[expose] public def Move (P Q : Multiset (I → Bool)) : Prop :=
  ∃ (i : I) (v : I → Bool) (R : Multiset (I → Bool)), v i ≠ t i ∧
    P = R + Multiset.replicate (k i) v ∧ Q = R + {update v i (t i)}

private abbrev reach := ReflTransGen (Move k t)

private lemma alongside {P Q : Multiset (I → Bool)} (r : reach k t P Q) (S : Multiset (I → Bool)) :
    reach k t (P + S) (Q + S) := by
  apply r.lift (· + S); rintro _ _ ⟨i, v, R, h, rfl, rfl⟩
  exact ⟨i, v, R + S, h, by ac_rfl, by ac_rfl⟩

private lemma combine {P Q X Y : Multiset (I → Bool)} (r : reach k t P Q) (s : reach k t X Y) :
    reach k t (P + X) (Q + Y) :=
  (alongside k t r X).trans (by simpa [add_comm] using alongside k t s Q)

private abbrev good (v : I → Bool) (b : Multiset (I → Bool)) :=
  ∃ R : Multiset (I → Bool), reach k t b (R + {v})

private lemma batch {v : I → Bool} (S : Multiset (Multiset (I → Bool)))
    (ok : ∀ p ∈ S, good k t v p) : ∃ R, reach k t S.sum (R + Multiset.replicate S.card v) := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using (ReflTransGen.refl : reach k t 0 0)⟩
  | cons b S ih =>
    obtain ⟨R, h⟩ := ok b (Multiset.mem_cons_self ..)
    obtain ⟨R', h'⟩ := ih (fun p hp => ok p (Multiset.mem_cons_of_mem hp))
    refine ⟨R + R', ?_⟩; rw [Multiset.sum_cons, Multiset.card_cons, Multiset.replicate_succ]
    simpa only [
      ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm] using combine k t h h'

private def bit (i : I) (b : Bool) := if b then t i else !(t i)

-- Read the recursive cube using the coordinate names in xs, in their chosen order.
private def readAt : (xs : List I) → (I → Bool) → Vertex (xs.map k) → (I → Bool)
  | [], base, _ => base
  | i :: xs, base, v => readAt xs (update base i (bit t i v.1)) v.2

private lemma read_update (xs : List I) (base : I → Bool) (v : Vertex (xs.map k))
    {i : I} (hi : i ∉ xs) (b : Bool) :
    readAt k t xs (update base i b) v = update (readAt k t xs base v) i b := by
  induction xs generalizing base with
  | nil => rfl
  | cons j xs ih =>
    have ne : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    change readAt k t xs (update (update base i b) j _) v.2 = _
    rw [update_comm ne, ih _ v.2 (fun m => hi (List.mem_cons_of_mem j m))]; rfl

private lemma adm (xs : List I) (nd : xs.Nodup) (base : I → Bool) :
    Adm (xs.map k) (fun v => good k t (readAt k t xs base v)) := by
  induction xs generalizing base with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨hi, nd⟩ := List.nodup_cons.mp nd
    refine ⟨?_, ih nd (update base i (!(t i))), ih nd (update base i (t i))⟩
    intro v S sz oks
    let x := readAt k t xs base v
    have lo : readAt k t (i :: xs) base (false, v) = update x i (!(t i)) :=
      read_update k t xs base v hi _
    have hi' : readAt k t (i :: xs) base (true, v) = update x i (t i) :=
      read_update k t xs base v hi _
    obtain ⟨R, hr⟩ := batch k t S oks; rw [sz, lo] at hr
    refine ⟨S.sum, ⟨R, hr.tail ?_⟩, le_rfl⟩
    exact ⟨i, update x i (!(t i)), R, by simp, rfl, by rw [hi', update_idem]⟩

private def encode : (xs : List I) → (I → Bool) → Vertex (xs.map k)
  | [], _ => ()
  | i :: xs, x => (decide (x i = t i), encode xs x)

private lemma decode_encode (xs : List I) (base x : I → Bool) (off : ∀ i ∉ xs, base i = x i) :
    readAt k t xs base (encode k t xs x) = x := by
  induction xs generalizing base with
  | nil => exact funext fun i => off i (by simp)
  | cons i xs ih =>
    apply ih; intro j hj; by_cases eq : j = i
    · subst j; simp [bit]; cases a : x i <;> cases b : t i <;> simp [encode, a, b]
    · rw [update_of_ne eq]; exact off j (by simp [eq, hj])

private lemma read_top (xs : List I) : readAt k t xs t (top (xs.map k)) = t := by
  induction xs with
  | nil => rfl
  | cons i xs ih => change readAt k t xs (update t i (t i)) _ = _; rwa [update_eq_self]

-- Put one singleton payload at the encoding of each physical pebble. This avoids
-- identifying a multiset of starting locations with an abstract size alone.
private lemma seed (xs : List I) (all : ∀ i, i ∈ xs) (P : Multiset (I → Bool)) :
    ∃ C : Cfg (Vertex (xs.map k)) (I → Bool), size C = P.card ∧ pay C = P ∧
      AllGood (fun v => good k t (readAt k t xs t v)) C := by
  classical
  induction P using Multiset.induction_on with
  | empty => exact ⟨0, by simp [size], by simp [pay], by simp [AllGood]⟩
  | cons x P ih =>
    obtain ⟨C, sz, py, ok⟩ := ih; let u := encode k t xs x
    let C' : Cfg (Vertex (xs.map k)) (I → Bool) := fun v => if v = u then {x} ::ₘ C v else C v
    have ds (v) : (C' v).card = (if v = u then 1 else 0) + (C v).card := by
      by_cases e : v = u <;> simp [C', e, add_comm]
    have dp (v) : (C' v).sum = (if v = u then {x} else 0) + (C v).sum := by
      by_cases e : v = u <;> simp [C', e]
    refine ⟨C', ?_, ?_, ?_⟩
    · change (∑ v, (C' v).card) = _; simp_rw [ds]
      rw [sum_add_distrib, Fintype.sum_ite_eq' u (fun _ => 1)]; simp [← sz, size, add_comm]
    · change (∑ v, (C' v).sum) = _; simp_rw [dp]
      rw [sum_add_distrib, Fintype.sum_ite_eq' u (fun _ => ({x} : Multiset (I → Bool)))]
      simp [← py, pay]
    · intro v b hb; by_cases e : v = u
      · subst v
        rcases Multiset.mem_cons.mp (show b ∈ {x} ::ₘ C u by simpa [C'] using hb) with h | h
        · subst b
          rw [show readAt k t xs t u = x from
            decode_encode k t xs t x (fun i h => (h (all i)).elim)]
          exact ⟨0, by simpa using (ReflTransGen.refl : reach k t {x} {x})⟩
        · exact ok u b h
      · exact ok v b (by simpa [C', e] using hb)

variable [Fintype I]

/-- **Chung's operational weighted-cube pebbling theorem.** On any finite coordinate set
with integer costs $k_i\ge2$, from any placement of at least $\prod_i k_i$ pebbles there is
a finite sequence of legal target-directed moves leaving a pebble at the specified target.
The costs need not be supplied in any particular order. The conclusion is reachability,
not just a bound on a weight or the existence of an abstract payload.

Source: F. R. K. Chung, [*Pebbling in hypercubes*, Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3);
H. Bergwerf, [*An Exploration of Graph Pebbling*, Theorem 5.15, p. 41](https://arxiv.org/pdf/2303.04590#page=43),
for the sorted directed cube. Here the payloads encode disjoint starting pebbles and
their witnesses are combined without spending a pebble twice. -/
public theorem deliver_one (hk : ∀ i, 2 ≤ k i) (P : Multiset (I → Bool))
    (hn : (∏ i, k i) ≤ P.card) : ∃ R, ReflTransGen (Move k t) P (R + {t}) := by
  classical
  let l := (univ : Finset I).toList
  let xs := l.mergeSort (fun i j => decide (k i ≤ k j))
  have perm : xs.Perm l := List.mergeSort_perm ..
  have nd : xs.Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have all (i : I) : i ∈ xs := perm.mem_iff.mpr (by simp [l])
  have sorted : (xs.map k).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    simpa only [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun i j => decide (k i ≤ k j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun i j => le_total (k i) (k j)) l
  have prod : (xs.map k).prod = ∏ i, k i := by
    rw [← List.prod_toFinset _ nd]; congr 1; ext; simp [all]
  obtain ⟨C, sz, py, ok⟩ := seed k t xs all P
  obtain ⟨S, one, works, le⟩ := hasGoodPayloads_top_of_prod_le_size sorted
    (by intro w hw; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact hk i)
    (adm k t xs nd t) ok (by rwa [prod, sz])
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp one
  obtain ⟨R, path⟩ := works b (Multiset.mem_singleton_self _)
  rw [read_top] at path; rw [Multiset.sum_singleton, py] at le
  obtain ⟨rest, eq⟩ := Multiset.le_iff_exists_add.mp le
  refine ⟨R + rest, ?_⟩; rw [eq]
  simpa only [add_assoc, add_comm, add_left_comm] using alongside k t path rest

private lemma cut {X : Type*} (P : Multiset X) {n : ℕ} (h : n ≤ P.card) :
    ∃ a b : Multiset X, a + b = P ∧ a.card = n := by
  classical
  obtain ⟨a, mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by
    rw [Multiset.card_powersetCard]; exact Nat.choose_pos h)
  obtain ⟨le, card⟩ := Multiset.mem_powersetCard.mp mem
  obtain ⟨b, eq⟩ := Multiset.le_iff_exists_add.mp le; exact ⟨a, b, eq.symm, card⟩

/-- **Delivering multiple pebbles from an arbitrary placement.** A placement of at least
$q\prod_i k_i$ pebbles can deliver $q$ pebbles to any prescribed corner by moves toward
that corner. The placements may have pebbles at many different vertices; no move away
from the target is necessary. This includes zero requests and the zero-dimensional cube.

Sources:
- Chung,
  [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3), for
  a single pebble and unequal coordinate costs.
- Herscovici, Hester and Hurlbert,
  [*t-Pebbling and Extensions*, Theorem 3.4 and proof, p. 19](https://arxiv.org/pdf/0905.3949v2#page=19),
  prove the ordinary cost-two cube result, even for a target distribution of $q$ pebbles, by
  splitting the stock into disjoint groups. Here each group supplies one pebble at the same
  chosen target using actual directed moves with arbitrary coordinate costs. -/
public theorem deliver_many (hk : ∀ i, 2 ≤ k i) (q : ℕ) (P : Multiset (I → Bool))
    (hn : q * (∏ i, k i) ≤ P.card) :
    ∃ R, ReflTransGen (Move k t) P (R + Multiset.replicate q t) := by
  induction q generalizing P with
  | zero => exact ⟨P, by simpa using (ReflTransGen.refl : reach k t P P)⟩
  | succ q ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨a, b, rfl, card⟩ := cut P (show (∏ i, k i) ≤ P.card by omega)
    rw [Multiset.card_add, card] at hn
    obtain ⟨r, p⟩ := deliver_one k t hk a card.ge
    obtain ⟨s, h⟩ := ih b (by omega)
    refine ⟨r + s, ?_⟩; rw [Multiset.replicate_succ, ← Multiset.singleton_add]
    simpa only [add_assoc, add_left_comm, add_comm] using combine k t p h

/-- **Unrestricted weighted cube move.** A flip in either direction is allowed. Equivalently
it is a target-directed step for some corner, which may vary from move to move.

Sources:
- Herscovici, Hester and Hurlbert,
  [*Generalizations of Graham’s Pebbling Conjecture*, §4.1, pp. 11–13](https://arxiv.org/pdf/0905.3197v1#page=11),
  define the positive-integer edge-cost rule: spend the edge cost at one endpoint and place one
  pebble at the other.
- Bergwerf, [Theorem 5.15 and Corollary 5.16, p. 41](https://arxiv.org/pdf/2303.04590#page=43),
  for the directed and undirected weighted cube thresholds; the unrestricted relation here
  permits a different direction on each step. -/
@[expose] public def FreeMove (P Q : Multiset (I → Bool)) : Prop := ∃ t, Move k t P Q

omit [Fintype I] in
/-- **Unrestricted moves correspond exactly to actual weighted cube edges.** Remove the
coordinate cost from a single pile and place one pebble at a corner differing in exactly
that coordinate. This characterization does not name an auxiliary target. It also shows
that a source pile with less than the specified cost cannot make the move.

Source: Chung, [*Pebbling in hypercubes*, weighted moves, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3),
and Bergwerf, [Corollary 5.16, p. 41](https://arxiv.org/pdf/2303.04590#page=43), for
allowing both directions on each cube edge. -/
public theorem freeMove_iff_flip (P Q : Multiset (I → Bool)) : FreeMove k P Q ↔
    ∃ (i : I) (x y : I → Bool) (R : Multiset (I → Bool)), x i ≠ y i ∧
      (∀ j, j ≠ i → x j = y j) ∧ P = R + Multiset.replicate (k i) x ∧ Q = R + {y} := by
  constructor
  · rintro ⟨t, i, x, R, ne, rfl, rfl⟩; refine ⟨i, x, update x i (t i), R, ?_, ?_, rfl, rfl⟩
    · simpa using ne
    · intro j h; rw [update_of_ne h]
  · rintro ⟨i, x, y, R, ne, off, rfl, rfl⟩
    have eq : update x i (y i) = y := by
      funext j; by_cases h : j = i
      · simp [h]
      · rw [update_of_ne h, off j h]
    exact ⟨y, i, x, R, ne, rfl, by rw [eq]⟩

/-- **Cost of a single-corner transfer.** Multiply the weights of exactly the coordinates
on which corners $s$ and $v$ differ. The empty product at the starting corner is one.

Source: Chung, [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3),
for the product of costs between opposite corners. Restricting to differing coordinates
gives the corresponding cost on a face. -/
@[expose] public def transferCost (s v : I → Bool) : ℕ := ∏ i, if s i = v i then 1 else k i

private lemma cost_update (s v : I → Bool) (i : I) (b : Bool) :
    transferCost k s (update v i b) = (if s i = b then 1 else k i) *
      ∏ j ∈ univ.erase i, if s j = v j then 1 else k j := by
  unfold transferCost; rw [← mul_prod_erase _ _ (mem_univ i)]; simp only [update_self]
  congr 1; apply prod_congr rfl; intro j hj; rw [update_of_ne (mem_erase.mp hj).1]

/-- **Exact potential conservation for moves toward the target corner.** Give a pebble
at $v$ the product of the costs of the coordinates in which $v$ already agrees with $t$.
Every directed sequence preserves the sum of these weights exactly. This is a necessary
accounting condition, not a feasibility test for pebbles initially split among corners.

Source: Bergwerf, [Theorem 5.15, p. 41](https://arxiv.org/pdf/2303.04590#page=43),
for the sharp opposite-stack obstruction. The conservation equality is the per-move
calculation for the weighted directed cube. -/
public theorem directed_weight_conserved {P Q : Multiset (I → Bool)}
    (path : ReflTransGen (Move k t) P Q) :
    (Q.map (transferCost k (fun i => !(t i)))).sum =
      (P.map (transferCost k (fun i => !(t i)))).sum := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    refine Eq.trans ?_ ih; obtain ⟨i, v, R, ne, rfl, rfl⟩ := step
    let o (j : I) := !(t j)
    have old : o i = v i := by change (!(t i)) = v i; cases h : t i <;> cases g : v i <;> simp_all
    change ((R + {update v i (t i)}).map (transferCost k o)).sum = _
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    change _ = (R.map (transferCost k o)).sum + k i * transferCost k o v
    rw [cost_update, show transferCost k o v = _ from
      (update_eq_self i v ▸ cost_update k o v i (v i))]
    simp only [old, ite_true, one_mul, ne, ite_false]

/-- **Potential obstruction for every legal sequence.** For any reference corner $s$, the
sum of the single-corner transfer costs of the pebbles cannot increase under unrestricted
moves. This is a necessary condition even when a proposed sequence is allowed to detour.

Source: Bergwerf, [Chapter 5, sharpness after Theorem 5.15, p. 41](https://arxiv.org/pdf/2303.04590#page=43),
for the opposite-corner obstruction. The reference-corner inequality here follows by
comparing a potential before and after one coordinate flip. -/
public theorem cost_nonincreasing (hk : ∀ i, 1 ≤ k i) (s : I → Bool) {P Q : Multiset (I → Bool)}
    (path : ReflTransGen (FreeMove k) P Q) :
    (Q.map (transferCost k s)).sum ≤ (P.map (transferCost k s)).sum := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    apply le_trans _ ih; obtain ⟨t, i, v, R, _, rfl, rfl⟩ := step
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    rw [cost_update,
      show transferCost k s v = _ from (update_eq_self i v ▸ cost_update k s v i (v i))]
    rw [← mul_assoc]; apply Nat.add_le_add_left; apply Nat.mul_le_mul_right
    have a : (if s i = t i then 1 else k i) ≤ k i := by split <;> simp_all
    exact a.trans (Nat.le_mul_of_pos_right _ (by split <;> have := hk i <;> omega))

omit [Fintype I] in
private lemma forget {P Q : Multiset (I → Bool)} (h : reach k t P Q) :
    ReflTransGen (FreeMove k) P Q :=
  ReflTransGen.mono (r := Move k t) (p := FreeMove k) (fun _ _ p => ⟨t, p⟩) P Q h

-- For a pile at s the singly directed route is exact: use a differing coordinate,
-- pay for all of its moves up front, and then route the smaller pile on the face.
omit [Fintype I] in
private lemma pay_edge (s : I → Bool) (i : I) (diff : s i ≠ t i) (n : ℕ) :
    reach k t (Multiset.replicate (n * k i) s) (Multiset.replicate n (update s i (t i))) := by
  induction n with
  | zero => simp only [Nat.zero_mul, Multiset.replicate_zero]; exact .refl
  | succ n ih =>
    have one : reach k t (Multiset.replicate (k i) s) {update s i (t i)} :=
      .single ⟨i, s, 0, diff, by simp, by simp⟩
    rw [Nat.succ_mul, Multiset.replicate_add, Multiset.replicate_succ, ← Multiset.singleton_add]
    simpa only [add_comm] using combine k t ih one

omit [DecidableEq I] in
private lemma cost_comm (a b : I → Bool) : transferCost k a b = transferCost k b a := by
  simp only [transferCost, eq_comm]

/-- **Exact directed transport of a stack between two corners.** A pile of
$\prod_{s_i\ne t_i}k_i$
pebbles at $s$ can be converted into exactly one pebble at $t$, with no unused pebbles.
The route need only flip coordinates on which the corners differ. This constructive
sufficiency does not require the costs to be sorted.

Source: Chung, [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3),
for the weighted coordinate-move rule. This exact stack transfer follows along one face. -/
public theorem transport_stack (s : I → Bool) :
    ReflTransGen (Move k t) (Multiset.replicate (transferCost k s t) s) {t} := by
  classical
  let missed (u : I → Bool) := univ.filter (fun i => u i ≠ t i)
  induction s using (measure (fun s => (missed s).card)).wf.induction with
  | h s ih =>
    by_cases atGoal : s = t
    · subst s
      simp only [transferCost, ite_true, prod_const_one, Multiset.replicate_one]; exact .refl
    have existsDiff : ∃ i, s i ≠ t i := by by_contra! h; exact atGoal (funext h)
    obtain ⟨i, hi⟩ := existsDiff
    let v := update s i (t i)
    have erase : missed v = (missed s).erase i := by
      ext j; by_cases eq : j = i <;> simp [missed, v, eq, update_of_ne]
    have smaller : (missed v).card < (missed s).card := by
      rw [erase]; exact card_erase_lt_of_mem (by simp [missed, hi])
    have factor : transferCost k s t = transferCost k v t * k i := by
      rw [cost_comm k s t, cost_comm k v t, show transferCost k t s = _ from
        (update_eq_self i s ▸ cost_update k t s i (s i))]
      simp [v, cost_update, Ne.symm hi, mul_comm]
    rw [factor]; exact (pay_edge k t s i hi _).trans (ih v smaller)

omit [Fintype I] in
private lemma free_add {P Q X Y : Multiset (I → Bool)} (p : ReflTransGen (FreeMove k) P Q)
    (q : ReflTransGen (FreeMove k) X Y) : ReflTransGen (FreeMove k) (P + X) (Q + Y) := by
  have lift {P Q} (s : ReflTransGen (FreeMove k) P Q) (r : Multiset (I → Bool)) :
      ReflTransGen (FreeMove k) (P + r) (Q + r) := by
    apply s.lift (· + r); rintro _ _ ⟨t, i, v, R, d, rfl, rfl⟩
    exact ⟨t, i, v, R + r, d, by ac_rfl, by ac_rfl⟩
  exact (lift p X).trans (by simpa only [add_comm] using lift q Q)

/-- **Stacked-source feasibility for an arbitrary demand multiset.** Start all $N$ pebbles
at corner $s$. A multiset $D$ of requested pebbles (possibly at different corners) is
simultaneously attainable with leftovers if and only if the sum of the transfer costs
from $s$ to all members of $D$, counted with multiplicity, is at most $N$. Costs may be
one. This is a statement for a single initial stack, not arbitrary starting placements.

Source: Herscovici, Hester and Hurlbert,
[*Generalizations of Graham’s Pebbling Conjecture*, §4.1, pp. 11–13](https://arxiv.org/pdf/0905.3197v1#page=11),
define integer edge costs and discuss the product of costs along a path. Here a single initial
pile supplies independent batches to the requested vertices. Exact transfers give sufficiency;
the reference-corner potential gives necessity. This is not a covering theorem for arbitrary
starting distributions. -/
public theorem stack_demand_iff (hk : ∀ i, 1 ≤ k i) (s : I → Bool) (N : ℕ)
    (D : Multiset (I → Bool)) :
    (∃ R, ReflTransGen (FreeMove k) (Multiset.replicate N s) (R + D)) ↔
      (D.map (transferCost k s)).sum ≤ N := by
  let cost (d : Multiset (I → Bool)) := (d.map (transferCost k s)).sum
  have exactRoute (d : Multiset (I → Bool)) :
      ReflTransGen (FreeMove k) (Multiset.replicate (cost d) s) d := by
    induction d using Multiset.induction_on with
    | empty => exact .refl
    | cons x d ih =>
      have each := forget k x (transport_stack k x s)
      rw [show cost (x ::ₘ d) = transferCost k s x + cost d by simp [cost], Multiset.replicate_add]
      exact free_add k each ih
  constructor
  · rintro ⟨R, path⟩; have h := cost_nonincreasing k hk s path
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      transferCost, ite_true, prod_const_one, nsmul_eq_mul, mul_one] at h
    exact (Nat.le_add_left ..).trans h
  · intro le; change cost D ≤ N at le
    obtain ⟨r, eq⟩ := Nat.exists_eq_add_of_le le
    refine ⟨Multiset.replicate r s, ?_⟩
    rw [eq, Multiset.replicate_add, add_comm (Multiset.replicate _ s)]
    exact free_add k (.refl) (exactRoute D)

/-- **Sharp worst-case threshold for arbitrary placements on the weighted cube.** For any
corner $t$ and any $q\ge0$, every placement of $N$ pebbles can deliver $q$ to $t$ exactly
when $N\ge q\prod_i k_i$. Directed moves toward $t$ suffice above threshold, and even
unrestricted moves fail below threshold when the entire stock is placed at the opposite
corner. This counts a multiset of $q$ simultaneous target pebbles, not $q$ separate runs.

Sources:
- Chung,
  [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3), for
  directed moves; Bergwerf,
  [Theorem 5.15 and Corollary 5.16, p. 41](https://arxiv.org/pdf/2303.04590#page=43), for the
  sharp one-pebble thresholds with costs listed in increasing order.
- Herscovici, Hester and Hurlbert,
  [*t-Pebbling and Extensions*, Theorem 3.4 and proof, p. 19](https://arxiv.org/pdf/0905.3949v2#page=19),
  for the cost-two cube and disjoint batches. Here the arbitrary-cost directed witnesses are
  combined, while a single opposite stack gives necessity even for unrestricted moves. -/
public theorem sharp_threshold (hk : ∀ i, 2 ≤ k i) (q N : ℕ) :
    let D := Multiset.replicate q t
    ((∀ P : Multiset (I → Bool), P.card = N → ∃ R, ReflTransGen (Move k t) P (R + D)) ↔
      q * (∏ i, k i) ≤ N) ∧
    ((∀ P : Multiset (I → Bool), P.card = N → ∃ R, ReflTransGen (FreeMove k) P (R + D)) ↔
      q * (∏ i, k i) ≤ N) := by
  let o (i : I) := !(t i)
  have necessary (h : ∀ P : Multiset (I → Bool), P.card = N → ∃ R,
      ReflTransGen (FreeMove k) P (R + Multiset.replicate q t)) : q * (∏ i, k i) ≤ N := by
    have bad := (stack_demand_iff k (fun i => Nat.le_trans (by decide) (hk i)) o N _).mp
      (h _ (Multiset.card_replicate ..))
    simpa [transferCost, o, nsmul_eq_mul] using bad
  constructor
  · refine ⟨fun all => necessary (fun P eq => ?_), fun le P eq => deliver_many k t hk q P (eq ▸ le)⟩
    obtain ⟨R, path⟩ := all P eq; exact ⟨R, forget k t path⟩
  · refine ⟨necessary, fun le P eq => ?_⟩
    obtain ⟨R, path⟩ := deliver_many k t hk q P (eq ▸ le); exact ⟨R, forget k t path⟩

section Grid

variable (n : I → ℕ)
private abbrev box := (i : I) → Fin (n i + 1)
private abbrev axes := Σ i : I, Fin (n i)
private def ones (v : axes n → Bool) (i : I) := univ.filter fun j : Fin (n i) => v ⟨i, j⟩ = true
private def project (v : axes n → Bool) : box n := fun i =>
  ⟨(ones n v i).card, Nat.lt_succ_of_le (by simpa using (card_le_univ (ones n v i)))⟩

/-- **Weighted move on a Cartesian product of paths.** The $i$-th path has vertices
$0,\ldots, n_i$. Spend $k_i$ pebbles at one grid point and place one at a neighboring
point, changing exactly one coordinate by one in either direction. A side of length
zero contributes no possible move.

Sources:
- Chung,
  [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3), for
  weighted cube moves. In
  [§3, Facts 8–9, p. 470](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=4),
  Fact 8 gives the ordinary cost-two grid threshold and Fact 9 gives directed one-pebble
  delivery to the zero corner on weighted grids.
- Herscovici, Hester and Hurlbert,
  [*Generalizations of Graham’s Pebbling Conjecture*, §4.1, pp. 11–13](https://arxiv.org/pdf/0905.3197v1#page=11),
  define the weighted Cartesian product. Bergwerf,
  [Lemma 6.3 and Theorem 6.5, p. 44](https://arxiv.org/pdf/2303.04590#page=46), projects a
  weighted cube onto a grid. His side lengths count vertices, whereas $n_i$ here counts edges. -/
@[expose] public def GridMove (P Q : Multiset ((i : I) → Fin (n i + 1))) : Prop :=
  ∃ (i : I) (u v : (i : I) → Fin (n i + 1)) (R : Multiset ((i : I) → Fin (n i + 1))),
    (∀ j, j ≠ i → u j = v j) ∧ ((u i).val + 1 = (v i).val ∨ (v i).val + 1 = (u i).val) ∧
    P = R + Multiset.replicate (k i) u ∧ Q = R + {v}

omit [Fintype I] [DecidableEq I] in
private lemma project_surj : Surjective (project n) := by
  classical
  intro u
  have part (i : I) : ∃ S : Finset (Fin (n i)), S.card = (u i).val := by
    have le : (u i).val ≤ n i := Nat.le_of_lt_succ (u i).isLt
    obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (n i))))
      (by simpa using le)
    exact ⟨S, hS⟩
  choose S hS using part; refine ⟨fun a => decide (a.2 ∈ S a.1), funext fun i => Fin.ext ?_⟩
  change (univ.filter (fun j : Fin (n i) => decide (j ∈ S i) = true)).card = _; simpa using hS i

omit [Fintype I] in
private lemma project_move (t : axes n → Bool) {P Q} (h : Move (fun a : axes n => k a.1) t P Q) :
    GridMove k n (P.map (project n)) (Q.map (project n)) := by
  classical
  obtain ⟨⟨i, b⟩, v, R, ne, rfl, rfl⟩ := h
  let z := update v (⟨i, b⟩ : axes n) (t ⟨i, b⟩)
  refine ⟨i, project n v, project n z, R.map (project n), ?_, ?_, by simp, by simp [z]⟩
  · intro j ji; apply Fin.ext; change (ones n v j).card = (ones n z j).card
    congr 1; ext x; have dif : (⟨j, x⟩ : axes n) ≠ ⟨i, b⟩ := fun eq => ji (congrArg Sigma.fst eq)
    simp [ones, z, update_of_ne dif]
  · have same (x : Fin (n i)) (h : x ≠ b) : z ⟨i, x⟩ = v ⟨i, x⟩ := by
      apply update_of_ne; simpa using h
    have newb : z ⟨i, b⟩ = t ⟨i, b⟩ := update_self ..
    change (ones n v i).card + 1 = (ones n z i).card ∨ (ones n z i).card + 1 = (ones n v i).card
    cases old : v ⟨i, b⟩ <;> cases new : t ⟨i, b⟩ <;> try exact (ne (old.trans new.symm)).elim
    · left; have ins : ones n z i = insert b (ones n v i) := by
        ext j; by_cases eq : j = b <;> simp [ones, eq, newb, new, same]
      rw [ins, card_insert_of_notMem (by simp [ones, old])]
    · right; have ins : ones n v i = insert b (ones n z i) := by
        ext j; by_cases eq : j = b <;> simp [ones, eq, old, same]
      rw [ins, card_insert_of_notMem (by simp [ones, newb, new])]

private abbrev heightCost (v : box n) := ∏ i, k i ^ (v i).val

omit [DecidableEq I] in
private lemma grid_budget (hk : ∀ i, 1 ≤ k i) {P Q : Multiset (box n)}
    (path : ReflTransGen (GridMove k n) P Q) :
    (Q.map (heightCost k n)).sum ≤ (P.map (heightCost k n)).sum := by
  classical
  induction path with
  | refl => rfl
  | tail _ step ih =>
    apply le_trans _ ih; obtain ⟨i, u, v, R, off, jump, rfl, rfl⟩ := step
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]; apply Nat.add_le_add_left
    change (∏ j, k j ^ (v j).val) ≤ k i * ∏ j, k j ^ (u j).val
    rw [← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => k j ^ (u j).val) (mem_univ i)]
    have same : (∏ j ∈ univ.erase i, k j ^ (u j).val) = ∏ j ∈ univ.erase i, k j ^ (v j).val :=
      prod_congr rfl fun j hj => by rw [off j (mem_erase.mp hj).1]
    rw [same, ← mul_assoc]; apply Nat.mul_le_mul_right
    rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by have := hk i; omega) (by omega)

omit [DecidableEq I] in
/-- **Exact multiple-pebble threshold for weighted grids.** In the Cartesian product of
paths of edge lengths $n_i$ and coordinate costs $k_i\ge2$, every placement of $N$ pebbles
can supply $q$ simultaneous pebbles at every specified single target (a separate problem
for each target) if and only if $N\ge q\prod_i k_i^{n_i}$. Sufficiency holds at interior
targets as well as corners. Opposite corners witness necessity for the worst target.

Sources:
- Chung,
  [Theorem 3, p. 469](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=3), and
  [§3, Facts 8–9, p. 470](https://www.math.ucsd.edu/~fan/mypaps/fanpap/119pebhyper.pdf#page=4):
  Fact 8 is the sharp cost-two grid result; Fact 9 gives one-pebble delivery to the zero corner
  by directed moves with coordinate costs.
- Bergwerf, [Theorem 5.15 and Corollary 5.16, p. 41](https://arxiv.org/pdf/2303.04590#page=43),
  and [Lemma 6.3 and Theorem 6.5, p. 44](https://arxiv.org/pdf/2303.04590#page=46), for the
  one-pebble weighted threshold over targets and its block Hamming-weight projection. A side
  with $n_i$ edges here has $n_i+1$ vertices in his convention. The simultaneous $q$ bound
  follows here by projecting the disjoint directed cube sequences. The lower bound uses opposite
  corners, not each interior target. -/
public theorem grid_threshold (hk : ∀ i, 2 ≤ k i) (q N : ℕ) :
    (∀ (t : (i : I) → Fin (n i + 1)) (P : Multiset ((i : I) → Fin (n i + 1))), P.card = N →
      ∃ R, ReflTransGen (GridMove k n) P (R + Multiset.replicate q t)) ↔
      q * (∏ i, k i ^ n i) ≤ N := by
  classical
  constructor
  · intro all
    let lo : box n := fun _ => 0; let hi : box n := fun i => Fin.last (n i)
    obtain ⟨R, path⟩ := all hi (Multiset.replicate N lo) (Multiset.card_replicate ..)
    have h := grid_budget k n (fun i => Nat.le_trans (by decide) (hk i)) path
    simp [heightCost, lo, hi] at h; omega
  · intro bound t P eq
    obtain ⟨t', ht⟩ := project_surj n t
    obtain ⟨P', hp⟩ := Multiset.map_surjective_of_surjective (project_surj n) P
    let k' (a : axes n) := k a.1
    have prod : (∏ a, k' a) = ∏ i, k i ^ n i := by rw [Fintype.prod_sigma]; simp [k']
    obtain ⟨R, path⟩ := deliver_many k' t' (fun a => hk a.1) q P' (by
      simpa only [prod, ← eq, ← hp, Multiset.card_map] using bound)
    refine ⟨R.map (project n), ?_⟩
    have mapped : ReflTransGen (GridMove k n) (P'.map (project n))
        ((R + Multiset.replicate q t').map (project n)) :=
      path.lift (Multiset.map (project n)) (fun _ _ => project_move k n t')
    simpa only [Multiset.map_add, Multiset.map_replicate, ht, hp] using mapped

end Grid


/-- **Two-dimensional grid steps are weighted moves on the box product of paths.** Under
projection to coordinates 0 and 1, the move above transports one pebble along exactly an
edge of the standard Cartesian product $P_{n_0+1}\mathbin{\Box}P_{n_1+1}$. A horizontal
move spends its own coordinate cost, as does a vertical move.

Source: H. Bergwerf, [*An Exploration of Graph Pebbling*, Theorem 6.5, p. 44](https://arxiv.org/pdf/2303.04590#page=46),
for products of paths. This identifies the coordinate model with Mathlib's box adjacency. -/
public theorem gridMove_two_iff (k n : Fin 2 → ℕ) (P Q : Multiset ((i : Fin 2) → Fin (n i + 1))) :
    GridMove k n P Q ↔ ∃ (u v : (i : Fin 2) → Fin (n i + 1))
      (R : Multiset ((i : Fin 2) → Fin (n i + 1))),
      ((pathGraph (n 0 + 1)) □ (pathGraph (n 1 + 1))).Adj (u 0, u 1) (v 0, v 1) ∧
      P = R + Multiset.replicate (if u 0 = v 0 then k 1 else k 0) u ∧ Q = R + {v} := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  constructor
  · rintro ⟨i, u, v, R, off, jump, rfl, rfl⟩; refine ⟨u, v, R, ?_, ?_, rfl⟩
    · rcases two i with rfl | rfl
      · exact Or.inl ⟨pathGraph_adj.mpr jump,off 1 (by decide)⟩
      · exact Or.inr ⟨pathGraph_adj.mpr jump,off 0 (by decide)⟩
    · rcases two i with rfl | rfl
      · simp [(pathGraph_adj.mpr jump).ne]
      · simp [off 0 (by decide)]
  · rintro ⟨u,v,R,edge,rfl,rfl⟩; rcases boxProd_adj.mp edge with ⟨adj,same⟩ | ⟨adj,same⟩
    · change u 1 = v 1 at same; change (pathGraph _).Adj (u 0) (v 0) at adj
      exact ⟨0, u, v, R, fun j h => (two j).resolve_left h ▸ same, pathGraph_adj.mp adj,
        by simp [adj.ne], rfl⟩
    · change u 0 = v 0 at same; change (pathGraph _).Adj (u 1) (v 1) at adj
      exact ⟨1, u, v, R, fun j h => (two j).resolve_right h ▸ same, pathGraph_adj.mp adj,
        by simp [same], rfl⟩

end SimpleGraph.CubePebbling
