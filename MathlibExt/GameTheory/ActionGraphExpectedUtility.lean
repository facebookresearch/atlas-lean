/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Expected utility for action-graph games

Fix the focal player's action and its incoming neighborhood. Each opponent chooses from a
finite menu of action names independently. A layer stores one probability per attainable
vector of neighborhood counts; adding an opponent merges transitions with the same endpoint.
The circuit wiring depends on the menus, not on any probability or payoff.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ActionGraph

open Finset Convexity

variable {A : Type*} [DecidableEq A] (S : Finset A)

/-- **Local count update.** A state $q$ records one natural count per name in the incoming
neighborhood $S$ of the focal action. A choice $a$ increases its matching count, if present.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Definitions 6.5.10–11, pp. 191–192; local update notation. -/
def bump (a : A) (q : S → ℕ) : S → ℕ := fun j => (if a = j.val then 1 else 0) + q j

/-- **Neighborhood occupancy.** For a pure opponent profile $x$, the entry at $j\in S$ counts
opponents choosing $j$. The focal player's action is not yet included.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Definition 6.5.10, p. 191, projected counts. -/
def occupancy {n : ℕ} (x : Fin n → A) (j : S) : ℕ := ∑ i, if x i = j.val then 1 else 0

/-- **Destination of a local transition.** The pair $(a,q)$ indexes a choice of action and a
previous occupancy vector. Its destination adds one occurrence of $a$ within $S$.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, pp. 191–192; indexing for the algorithm given here. -/
def target (e : A × (S → ℕ)) := bump S e.1 e.2

/-- **Attainable table keys.** With $n$ opponents and finite action menus $M_i$, start at zero
and insert each player's possible actions. Equal resulting count vectors are stored only once.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, pp. 191–192, configurations; this layer construction is given here. -/
def keys : (n : ℕ) → (Fin n → Finset A) → Finset (S → ℕ)
  | 0, _ => {0}
  | n + 1, M => (M 0 ×ˢ keys n (fun i => M i.succ)).image (target S)

/-- **Table of cached scalars.** Store $f(q)$ once for each key in the finite set $K$, using
an array indexed by a fixed enumeration. A lookup outside $K$ returns zero.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; the shared array is an implementation
choice made here. -/
noncomputable def cache {Q : Type*} [DecidableEq Q] (K : Finset Q) (f : Q → ℝ) : Q → ℝ :=
  let e := Fintype.equivFin ↥K
  let row := Vector.ofFn (fun i => f (e.symm i).val)
  fun q => if h : q ∈ K then row[(e ⟨q, h⟩).val] else 0

private lemma cache_hit {Q : Type*} [DecidableEq Q] (K : Finset Q) (f : Q → ℝ) {q} (h : q ∈ K) :
    cache K f q = f q := by simp [cache, h]

/-- **Occupancy convolution.** A cached layer contains the joint mass of each attainable
opponent-count vector. In a transition from $q$ with action $a$, multiply the old mass by
the player's weight at $a$, then add it to the bucket for the updated counts. The weights
$w_i(a)$ can be arbitrary real inputs; the expectation interpretation uses mixed strategies.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; this division-free implementation is
constructed here. -/
noncomputable def masses : (n : ℕ) → (Fin n → Finset A) → (Fin n → A → ℝ) → (S → ℕ) → ℝ
  | 0, _, _ => cache {0} (fun _ => 1)
  | n + 1, M, w =>
    let old := masses n (fun i => M i.succ) (fun i => w i.succ)
    let edges := M 0 ×ˢ keys S n (fun i => M i.succ)
    cache (edges.image (target S)) fun z =>
      ∑ e ∈ edges with target S e = z, w 0 e.1 * old e.2

private lemma eval_step {n : ℕ} (M : Fin (n + 1) → Finset A) (w : Fin (n + 1) → A → ℝ)
    (u : (S → ℕ) → ℝ) :
    ∑ z ∈ keys S (n + 1) M, masses S (n + 1) M w z * u z = ∑ a ∈ M 0, w 0 a *
      ∑ q ∈ keys S n (fun i => M i.succ), masses S n (fun i => M i.succ) (fun i => w i.succ) q *
        u (bump S a q) := by
  let K := keys S n (fun i => M i.succ)
  let v := masses S n (fun i => M i.succ) (fun i => w i.succ)
  let E := M 0 ×ˢ K
  let f (z : S → ℕ) := ∑ e ∈ E with target S e = z, w 0 e.1 * v e.2
  change ∑ z ∈ E.image (target S), cache _ f z * u z = _
  calc
    _ = ∑ z ∈ E.image (target S), ∑ e ∈ E with target S e = z,
          w 0 e.1 * v e.2 * u (target S e) := by
        apply sum_congr rfl
        intro z hz
        rw [cache_hit _ _ hz, show f z = _ from rfl, sum_mul]
        exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ = ∑ e ∈ E, w 0 e.1 * v e.2 * u (target S e) :=
        sum_fiberwise_of_maps_to (fun _ he => mem_image_of_mem _ he) _
    _ = _ := by simp only [E, sum_product, target, mul_sum, mul_assoc, K, v]

private abbrev consProfile {n : ℕ} (M : Fin (n + 1) → Finset A) (a : M 0)
    (x : (i : Fin n) → M i.succ) : (i : Fin (n + 1)) → M i :=
  Fin.cons (α := fun i => ↥(M i)) a x

private lemma occupancy_cons {n : ℕ} (M : Fin (n + 1) → Finset A) (a : M 0)
    (x : (i : Fin n) → M i.succ) : occupancy S (fun i => (consProfile M a x i).val) =
      bump S a (occupancy S fun i => (x i).val) := by
  funext j
  simp only [occupancy, Fin.sum_univ_succ, consProfile, bump, Fin.cons_zero, Fin.cons_succ]

private lemma eval_profiles (n : ℕ) (M : Fin n → Finset A) (w : Fin n → A → ℝ)
    (u : (S → ℕ) → ℝ) :
    ∑ z ∈ keys S n M, masses S n M w z * u z =
      ∑ x : (i : Fin n) → M i, (∏ i, w i (x i)) * u (occupancy S (fun i => x i)) := by
  induction n generalizing u with
  | zero =>
    have hz (x : Fin 0 → A) : occupancy S x = 0 := by funext j; simp [occupancy]
    simp [keys, masses, cache_hit, hz]
  | succ n ih =>
    rw [eval_step, ← Equiv.sum_comp (Fin.consEquiv (fun i => ↥(M i))), Fintype.sum_prod_type,
      ← sum_coe_sort (M 0)]
    apply sum_congr rfl
    intro a _
    rw [ih _ _ (fun q => u (bump S a q)), mul_sum]
    apply sum_congr rfl
    intro x _
    change _ = (∏ i, w i (consProfile M a x i)) * u (occupancy S fun i => consProfile M a x i)
    rw [occupancy_cons, Fin.prod_univ_succ]
    simp only [consProfile, Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- **Readout for one action.** Given focal action $a$ with incoming neighborhood $S$, each
opponent $i$ supplies a menu $M_i$ and weights $w_i$. Build its joint occupancy table once.
Weight each attainable count vector by its stored mass and look up the payoff $u$ after
adding the focal choice. This includes a self-loop exactly when $a\in S$.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; the readout is defined here. -/
noncomputable def actionValue {n : ℕ} (a : A) (M : Fin n → Finset A) (w : Fin n → A → ℝ)
    (u : (S → ℕ) → ℝ) : ℝ :=
  let table := masses S n M w
  ∑ q ∈ keys S n M, table q * u (bump S a q)

/-- **Expected utility of a focal action.** Let the action set be finite. Opponent $i$ has menu
$M_i$ and chooses independently with distribution $p_i$. The focal action $a$ and its incoming
neighborhood $S$ are fixed. For the local payoff table $u$, the occupancy algorithm sums each
cached mass times the payoff at the counts including $a$. This equals the expectation over all
pure opponent profiles, weighted by the product of their probabilities. Values of $u$ at
unreachable counts are unused.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; correctness of the local convolution is
proved here, with unavailable actions given weight zero. -/
theorem expectedUtility_eq_profiles {n : ℕ} [Fintype A] (a : A) (M : Fin n → Finset A)
    (p : Fin n → StdSimplex ℝ A) (hp : ∀ i, (p i).weights.support ⊆ M i) (u : (S → ℕ) → ℝ) :
    actionValue S a M (fun i b => (p i).weights b) u =
      ∑ x : Fin n → A, (∏ i, (p i).weights (x i)) * u (bump S a (occupancy S x)) := by
  rw [actionValue, eval_profiles]
  apply Fintype.sum_of_injective (fun (x : (i : Fin n) → M i) i => (x i).val)
    (fun x y h => funext fun i => Subtype.ext (congrFun h i))
  · intro x hx
    have he : ∃ i, x i ∉ M i := by
      by_contra! h
      exact hx ⟨fun i => ⟨x i, h i⟩, rfl⟩
    obtain ⟨i, hi⟩ := he
    have hz := Finsupp.notMem_support_iff.mp (fun h => hi (hp i h))
    rw [prod_eq_zero (mem_univ i) hz, zero_mul]
  · intro x; rfl

/-- **Expected utility with mixed focal play.** Let the action set be finite. The graph assigns each
action $a$ a neighborhood $S(a)$ and payoff table $u_a$. The opponents choose independently, and
each opponent’s distribution is supported on the finite menu used to build the tables. If the focal
player independently uses distribution $r$, the weighted sum of the per-action table outputs equals
its full expected payoff over focal actions and opponent profiles. The current player contributes
one count when its own action belongs to its incoming neighborhood.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; the outer mixture is made explicit here. -/
theorem mixedUtility_eq_profiles {n : ℕ} [Fintype A] (N : A → Finset A) (r : StdSimplex ℝ A)
    (M : Fin n → Finset A) (p : Fin n → StdSimplex ℝ A) (hp : ∀ i, (p i).weights.support ⊆ M i)
    (u : (a : A) → (N a → ℕ) → ℝ) :
    (∑ a, r.weights a * actionValue (N a) a M (fun i b => (p i).weights b) (u a)) =
    ∑ a, r.weights a * ∑ x : Fin n → A,
      (∏ i, (p i).weights (x i)) * u a (bump (N a) a (occupancy (N a) x)) := by
  simp_rw [expectedUtility_eq_profiles _ _ _ _ hp]

/-- **Which counts are stored.** The keys for menus $M_i$ are exactly the projected counts of
legal opponent profiles. They depend only on the allowed actions, not on the players' weights.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Definition 6.5.10 and Theorem 6.5.12, pp. 191–192; the key-set
characterization for this algorithm is proved here. -/
theorem mem_keys_iff (n : ℕ) (M : Fin n → Finset A) (q : S → ℕ) :
    q ∈ keys S n M ↔ ∃ x : (i : Fin n) → M i, occupancy S (fun i => x i) = q := by
  induction n generalizing q with
  | zero =>
    have hz (x : Fin 0 → A) : occupancy S x = 0 := by funext j; simp [occupancy]
    simp [keys, hz, eq_comm]
  | succ n ih =>
    constructor
    · rintro h
      obtain ⟨⟨a, z⟩, hz, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hk⟩ := mem_product.mp hz
      obtain ⟨x, rfl⟩ := (ih _ _).mp hk
      exact ⟨consProfile M ⟨a, ha⟩ x, occupancy_cons S M _ x⟩
    · rintro ⟨x, rfl⟩
      let y := Fin.tail x
      refine mem_image.mpr ⟨((x 0).val, occupancy S fun i => (y i).val),
        mem_product.mpr ⟨(x 0).property, (ih _ _).mpr ⟨y, rfl⟩⟩, ?_⟩
      funext j; simp only [target, bump, occupancy, Fin.sum_univ_succ, y, Fin.tail]

private lemma card_keys_le (n : ℕ) (M : Fin n → Finset A) :
    (keys S n M).card ≤ (n + 1) ^ S.card := by
  let K := keys S n M
  have hb (q : K) (j : S) : q.val j ≤ n := by
    obtain ⟨x, hx⟩ := (mem_keys_iff S n M q.val).mp q.property
    rw [← hx]
    exact (sum_le_sum (s := (univ : Finset (Fin n))) (g := fun _ => 1)
      (fun i _ => by split <;> decide)).trans_eq (by simp)
  let f (q : K) (j : S) : Fin (n + 1) := ⟨q.val j, Nat.lt_succ_of_le (hb q j)⟩
  have hi : Function.Injective f := fun q z h =>
    Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j))
  simpa [K, Fintype.card_fun] using Fintype.card_le_of_injective f hi

/-- **Arithmetic gates in the probability layers.** For menus $M_i$ and neighborhood $S$,
count one multiplication and one addition to a zero-initialized accumulator per incoming
transition in each bucket. Each old mass is a shared array entry. Constants, integer keys,
wiring and reads are not real arithmetic gates; the final payoff dot product is counted
separately.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; this operation count is defined here. -/
def layerGates : (n : ℕ) → (Fin n → Finset A) → ℕ
  | 0, _ => 0
  | n + 1, M =>
    let E := M 0 ×ˢ keys S n (fun i => M i.succ)
    layerGates n (fun i => M i.succ) +
      ∑ z ∈ E.image (target S), ∑ _e ∈ E with target S _e = z, 2

private lemma layer_bound (n m : ℕ) (M : Fin n → Finset A) (hne : ∀ i, (M i).Nonempty)
    (hm : ∀ i, (M i).card ≤ m) : layerGates S n M ≤ 2 * n * m * (keys S n M).card := by
  induction n with
  | zero => simp [layerGates]
  | succ n ih =>
    let K := keys S n (fun i => M i.succ)
    let E := M 0 ×ˢ K
    obtain ⟨a, ha⟩ := hne 0
    have inc : K.card ≤ (keys S (n + 1) M).card := by
      apply card_le_card_of_injOn (bump S a)
      · intro q hq; exact mem_image.mpr ⟨(a, q), mem_product.mpr ⟨ha, hq⟩, rfl⟩
      · intro q _ z _ h; exact funext fun j => Nat.add_left_cancel (congrFun h j)
    have hc := ih (fun i => M i.succ) (fun i => hne i.succ) (fun i => hm i.succ)
    have cnt : (∑ z ∈ E.image (target S), ∑ _e ∈ E with target S _e = z, 2) = E.card * 2 := by
      rw [sum_fiberwise_of_maps_to (fun e he => mem_image_of_mem (target S) he) (fun _ => 2)]
      simp
    change _ + (∑ z ∈ E.image (target S), ∑ _e ∈ E with target S _e = z, 2) ≤ _
    rw [cnt, show E.card = (M 0).card * K.card from card_product _ _]
    calc
      _ ≤ 2 * n * m * K.card + (m * K.card) * 2 := by gcongr; exact hm 0
      _ = 2 * (n + 1) * m * K.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ inc

/-- **Sparse and bounded-neighborhood costs.** Suppose each of the $n$ opponents has a nonempty menu
of size at most $m$. Let $d=|S|$ be the size of the focal action’s incoming neighborhood and $K$ the
number of attainable opponent-count vectors. The circuit for a fixed focal action, including two
gates per final table entry for its payoff dot product, uses at most $(2nm+2)K$ arithmetic gates,
hence at most $(2nm+2)(n+1)^d$. Adding the fixed focal contribution translates the keys injectively,
so $K$ counts distinct payoff-table addresses. This is a real-arithmetic bound, not a bit-complexity
estimate. Focal mixing uses one such computation per focal action and two additional gates per
action to aggregate their values.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; the explicit bounds and counting
convention are proved here for this convolution. -/
theorem utility_gate_bounds (n m : ℕ) (M : Fin n → Finset A) (hne : ∀ i, (M i).Nonempty)
    (hm : ∀ i, (M i).card ≤ m) :
    let K := (keys S n M).card
    layerGates S n M + 2 * K ≤ (2 * n * m + 2) * K ∧
      (2 * n * m + 2) * K ≤ (2 * n * m + 2) * (n + 1) ^ S.card := by
  dsimp only
  exact ⟨by rw [add_mul]; exact Nat.add_le_add_right (layer_bound S n m M hne hm) _,
    Nat.mul_le_mul_left _ (card_keys_le S n M)⟩

/-- **Readout cost by payoff-table size.** Let $B$ be the focal player's finite menu and $N(a)$
the incoming action neighborhood for each $a\in B$. If each of the $n$ opponents has a nonempty
menu of size at most $m$, write $K_a$ for the number of attainable opponent-count vectors on
$N(a)$. Mixing the computed payoffs over $B$ uses at most $(2nm+2)\sum_{a\in B}K_a+2|B|$
real arithmetic gates, allowing two gates to include each action in the weighted sum.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; the table-sensitive bound for this
particular sum of circuits is proved here. -/
theorem mixed_gate_bound_by_entries (B : Finset A) (N : A → Finset A) (n m : ℕ)
    (M : Fin n → Finset A) (hne : ∀ i, (M i).Nonempty) (hm : ∀ i, (M i).card ≤ m) :
    (∑ a ∈ B, (layerGates (N a) n M + 2 * (keys (N a) n M).card + 2)) ≤
      (2 * n * m + 2) * (∑ a ∈ B, (keys (N a) n M).card) + 2 * B.card := by
  calc
    _ ≤ ∑ a ∈ B, ((2 * n * m + 2) * (keys (N a) n M).card + 2) :=
      sum_le_sum fun a _ => Nat.add_le_add_right (utility_gate_bounds (N a) n m M hne hm).1 _
    _ = _ := by simp [sum_add_distrib, mul_sum, Nat.mul_comm 2 B.card]

/-- **Gate bound for the mixed action sum.** Let $N(a)$ be the incoming neighborhood of action
$a$ and let $d$ bound its size for every action. With $n$ opponents, each having a nonempty
menu of at most $m$ actions, summing the conditional values with the focal probabilities
costs at most $|A|((2nm+2)(n+1)^d+2)$ real additions and multiplications. The count includes
the local payoff readouts and one multiply-add per focal action, with shared table entries,
not bit operations or the cost of setting up integer addresses.

Source: Shoham and Leyton-Brown, [*Multiagent Systems*](https://www.masfoundations.org/download.html),
Revision 1.1 (2010), §6.5.3, Theorem 6.5.12, p. 192; this explicit circuit bound for the
mixed sum is proved here. -/
theorem mixed_gate_bound [Fintype A] (N : A → Finset A) (n m d : ℕ) (M : Fin n → Finset A)
    (hne : ∀ i, (M i).Nonempty) (hm : ∀ i, (M i).card ≤ m) (hd : ∀ a, (N a).card ≤ d) :
    (∑ a, (layerGates (N a) n M + 2 * (keys (N a) n M).card + 2)) ≤
      Fintype.card A * ((2 * n * m + 2) * (n + 1) ^ d + 2) := by
  calc
    _ ≤ ∑ _a : A, ((2 * n * m + 2) * (n + 1) ^ d + 2) := by
        refine sum_le_sum fun a _ => Nat.add_le_add_right ?_ 2
        obtain ⟨h₁, h₂⟩ := utility_gate_bounds (N a) n m M hne hm
        exact (h₁.trans h₂).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (hd a)))
    _ = _ := by simp

end MathlibExt.GameTheory.ActionGraph
