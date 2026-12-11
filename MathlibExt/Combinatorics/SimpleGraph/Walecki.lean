/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.SplitIfs

/-!
# Walecki decompositions of complete graphs

Read the cyclic residues in the zigzag order $0,1,-1,2,-2,\ldots$. Consecutive entries
are exactly the distinct pairs with sum zero or one modulo the number of residues. Translating
by $r$ pairs the sum classes $2r,2r+1$. Closing each path through one extra vertex gives
the odd-order construction; for even order an unpaired class supplies the matching leave.
-/

namespace SimpleGraph

namespace Walecki

-- The inverse sends the lower half of the residues to odd positions (except zero) and
-- the upper half to even positions. These formulas work for both parities of n.
private def zig (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val % 2 = 0 then (if i.val = 0 then 0 else n - i.val / 2)
    else (i.val + 1) / 2, by split_ifs <;> omega⟩
  invFun j := ⟨if 2 * j.val ≤ n then 2 * j.val - 1 else 2 * (n - j.val), by split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv j := by apply Fin.ext; dsimp only; split_ifs <;> omega

private lemma zig_adj {n : ℕ} (i j : Fin n) :
    (pathGraph n).Adj i j ↔ i ≠ j ∧ (zig n i + zig n j).val ≤ 1 := by
  rw [pathGraph_adj, Fin.val_add_eq_ite, Ne, Fin.ext_iff]
  dsimp only [zig, Equiv.coe_fn_mk]; split_ifs <;> omega

private def order {n : ℕ} (r : Fin n) : Equiv.Perm (Fin n) :=
  (zig n).trans (finCycle r)

private lemma shift {n : ℕ} (r : Fin n) (hr : 2 * r.val + 1 < n) (i j : Fin n) :
    (order r i + order r j).val / 2 = r.val ↔ (zig n i + zig n j).val ≤ 1 := by
  have eq : order r i + order r j = (zig n i + zig n j) + (r + r) := by
    change (_ + r) + (_ + r) = _; ac_rfl
  rw [eq]; generalize zig n i + zig n j = z
  rw [Fin.val_add_eq_ite, Fin.val_add_eq_of_add_lt (a := r) (b := r) (by omega)]
  have := z.isLt
  split <;> omega

/-- **Walecki's path factors on cyclic labels.** Two distinct labels are adjacent if the least
nonnegative residue of their sum modulo $n$ equals $2r$ or $2r+1$ as a natural number. The
index $r$ itself is not reduced modulo $n$. For $n=2m$ or $n=2m+1$, the spanning paths have
indices $0\le r<m$; on six labels the factor with index three is empty.

Source: A. Bahmanian and C. A. Rodger, *What are graph amalgamations?*,
[§1, p. 1, Figure 1](https://arxiv.org/pdf/1710.03844v1#page=1), for the rotation of Walecki's
initial cycle. The modular edge-membership test for this labeling is derived here. -/
@[expose] public def pathFactor (n r : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x + y).val / 2 = r
  symm.symm x y h := ⟨h.1.symm, by simpa [add_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

private def pathIso {n : ℕ} (r : Fin n) (hr : 2 * r.val + 1 < n) :
    pathGraph n ≃g pathFactor n r.val where
  toEquiv := order r
  map_rel_iff' := by
    intro i j; change (order r i ≠ order r j ∧ _) ↔ _
    rw [(order r).injective.ne_iff, shift r hr, zig_adj]

private lemma ends {n : ℕ} (r : Fin n) (hr : 2 * r.val + 1 < n) (i : Fin n) :
    ((order r i).val = r.val ∨ (order r i).val = r.val + (n + 1) / 2) ↔
      i.val = 0 ∨ i.val + 1 = n := by
  change (↑(zig n i + r) = r.val ∨ (zig n i + r).val = r.val + (n + 1) / 2) ↔ _
  rw [Fin.val_add_eq_ite]; dsimp only [zig, Equiv.coe_fn_mk]; split_ifs <;> omega

/-- **Closing Walecki's paths through one new vertex.** Keep factor $r$ on the cyclic labels
$0,\ldots,n-1$ and join the extra vertex to labels $r$ and $r+\lceil n/2\rceil$ when in range.
For $n=2m$ or $n=2m+1$ the spanning cycles have indices $0\le r<m$; for $n=2m+1$ the final
factor $r=m$ is instead the perfect matching.

Source: A. Bahmanian and C. A. Rodger, *What are graph amalgamations?*,
[§1, p. 1, Figure 1](https://arxiv.org/pdf/1710.03844v1#page=1), for Walecki's rotation around
a fixed vertex. The endpoint formulas and identification of the final factor in these labels
are derived here. -/
@[expose] public def cycleFactor (n r : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj
    | none, none => False
    | none, some x | some x, none => x.val = r ∨ x.val = r + (n + 1) / 2
    | some x, some y => (pathFactor n r).Adj x y
  symm.symm := by rintro (_ | x) (_ | y) h <;> first | exact h | exact h.symm
  loopless.irrefl := by
    rintro (_ | x) h
    · exact h
    · exact h.ne rfl

-- For n + 1 ≥ 2 this natural-number test includes the closing (last, first) edge.
private lemma cycle_iff {n : ℕ} (hn : 0 < n) (i j : Fin (n + 1)) :
    (cycleGraph (n + 1)).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n) ∨
        (j.val = 0 ∧ i.val = n) := by
  rw [cycleGraph_adj']
  have hij := Fin.intCast_val_sub_eq_sub_add_ite i j
  have hji := Fin.intCast_val_sub_eq_sub_add_ite j i
  split_ifs at hij hji <;> omega

private def cycleIso {n : ℕ} (r : Fin n) (hr : 2 * r.val + 1 < n) :
    cycleGraph (n + 1) ≃g cycleFactor n r.val where
  toEquiv := (finSuccEquiv n).trans (Equiv.optionCongr (order r))
  map_rel_iff' := by
    intro i j
    change (cycleFactor n _).Adj (Option.map (order r) (finSuccEquiv n i))
      (Option.map (order r) (finSuccEquiv n j)) ↔ _
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [cycleFactor]
    · simp only [finSuccEquiv_zero, finSuccEquiv_succ, Option.map_none, Option.map_some]
      change (_ ∨ _) ↔ _; rw [ends r hr, cycle_iff (n := n) (by omega)]
      simp [or_comm]
    · simp only [finSuccEquiv_zero, finSuccEquiv_succ, Option.map_none, Option.map_some]
      change (_ ∨ _) ↔ _; rw [ends r hr, cycle_iff (n := n) (by omega)]
      simp
    · simp only [finSuccEquiv_succ, Option.map_some]
      change (pathFactor n r.val).Adj ((pathIso r hr) i) ((pathIso r hr) j) ↔ _
      rw [(pathIso r hr).map_adj_iff, pathGraph_adj, cycle_iff (n := n) (by omega)]
      simp only [Fin.val_succ]; omega

public instance (n r : ℕ) : DecidableRel (pathFactor n r).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

public instance (n r : ℕ) : DecidableRel (cycleFactor n r).Adj := by
  rintro (_ | x) (_ | y)
  · exact isFalse id
  · exact inferInstanceAs (Decidable (_ ∨ _))
  · exact inferInstanceAs (Decidable (_ ∨ _))
  · exact inferInstanceAs (Decidable ((pathFactor n r).Adj _ _))

/-- **Hamilton path decomposition of an even complete graph.** For $m\ge0$, the $m$ path
factors on $2m$ vertices are each isomorphic to the spanning path and partition all edges.
At $m=0$ both the edge set and the family of factors are empty.

Source: D. Bryant, H. C. Hang and S. Herke, *Hamilton path decompositions of complete
multipartite graphs*, [introduction, p. 1](https://arxiv.org/pdf/1710.04757v2#page=1), for
the even-order Hamilton path decomposition, attributed there to Walecki. The vacuous case
$m=0$ is checked here. -/
public theorem even_paths (m : ℕ) :
    (∀ r : Fin m, Nonempty (pathGraph (2 * m) ≃g pathFactor (2 * m) r.val)) ∧
    ∀ x y : Fin (2 * m), x ≠ y → ∃! r : Fin m, (pathFactor (2 * m) r.val).Adj x y := by
  constructor
  · intro r; exact ⟨pathIso (⟨r.val, by omega⟩ : Fin (2 * m)) (by dsimp; omega)⟩
  · intro x y ne
    refine ⟨⟨(x + y).val / 2, by have := (x + y).isLt; omega⟩, ⟨ne, rfl⟩, ?_⟩
    intro j hj; exact Fin.ext hj.2.symm

private lemma spokes_even (m : ℕ) (y : Fin (2 * m)) :
    ∃! r : Fin m, y.val = r.val ∨ y.val = r.val + (2 * m + 1) / 2 := by
  refine ⟨⟨if y.val < m then y.val else y.val - m, by split <;> omega⟩, ?_, ?_⟩
  · dsimp only; split <;> omega
  · intro s hit; apply Fin.ext; dsimp only; split <;> omega

/-- **Hamilton cycle decomposition of an odd complete graph.** For $m\ge0$, the edges of
$K_{2m+1}$ partition into $m$ spanning cycles. The vertices are $2m$ cyclic labels and
one extra vertex, and each factor is isomorphic to the full cycle graph. At $m=0$ the
single vertex has no edges and there are no cycles in the family.

Source: A. Bahmanian and C. A. Rodger, *What are graph amalgamations?*,
[§1, p. 1, and §2, Theorem 2.1, p. 4](https://arxiv.org/pdf/1710.03844v1#page=4), for the
odd-order simple-graph decomposition, attributed there to Walecki. The vacuous case $m=0$ is
checked here. -/
public theorem odd_cycles (m : ℕ) :
    (∀ r : Fin m, Nonempty (cycleGraph (2 * m + 1) ≃g cycleFactor (2 * m) r.val)) ∧
    ∀ x y : Option (Fin (2 * m)), x ≠ y → ∃! r : Fin m, (cycleFactor (2 * m) r.val).Adj x y := by
  constructor
  · intro r; exact ⟨cycleIso (⟨r.val, by omega⟩ : Fin (2 * m)) (by dsimp; omega)⟩
  · rintro (_ | x) (_ | y) ne
    · exact (ne rfl).elim
    · exact spokes_even m y
    · exact spokes_even m x
    · exact (even_paths m).2 x y (fun eq => ne (congrArg some eq))

-- The remaining pairs on an odd number of residues sum to 2m, except for the middle
-- residue m, whose partner would be itself. Pair that residue with the extra vertex.
private def partner (m : ℕ) : Option (Fin (2 * m + 1)) → Option (Fin (2 * m + 1))
  | none => some ⟨m, by omega⟩
  | some x => if x.val = m then none else some x.rev

private abbrev leave (m : ℕ) : (⊤ : SimpleGraph (Option (Fin (2 * m + 1)))).Subgraph :=
  SimpleGraph.toSubgraph (G := ⊤) (cycleFactor (2 * m + 1) m) le_top

private lemma leave_iff (m : ℕ) (x y : Option (Fin (2 * m + 1))) :
    (leave m).Adj x y ↔ partner m x = y := by
  cases x with
  | none =>
    cases y with
    | none => simp [partner, leave, cycleFactor, SimpleGraph.toSubgraph]
    | some y =>
      change (y.val = m ∨ _) ↔ some _ = some y
      simp only [Option.some.injEq, Fin.ext_iff]; have := y.isLt; omega
  | some x =>
    cases y with
    | none =>
      change (x.val = m ∨ _) ↔ (if x.val = m then none else some x.rev) = none
      have := x.isLt; split_ifs <;> simp_all; omega
    | some y =>
      change (x ≠ y ∧ (x + y).val / 2 = m) ↔ (if x.val = m then none else some x.rev) = some y
      have hx := x.isLt; have hy := y.isLt
      have hsum : (x + y).val / 2 = m ↔ x.val + y.val = 2 * m := by
        rw [Fin.val_add_eq_ite]; split <;> omega
      rw [hsum]; by_cases mid : x.val = m
      · simp only [mid, ite_true, reduceCtorEq, iff_false, not_and, Fin.ext_iff, ne_eq]; omega
      · simp only [mid, ite_false, Option.some.injEq, Fin.ext_iff, Fin.val_rev, ne_eq]; omega

/-- **The final modular factor is a perfect matching.** On $2m+1$ residues and one extra vertex,
factor $m$ pairs the extra vertex with $m$ and every other residue $x$ with $2m-x$.

Source: A. Bahmanian and C. A. Rodger, *What are graph amalgamations?*,
[§2, Theorem 2.1, p. 4](https://arxiv.org/pdf/1710.03844v1#page=4), for the 1-factor leave in
the theorem attributed to Walecki. Its identification with this explicit factor is derived here. -/
public theorem lastFactor_isPerfectMatching (m : ℕ) :
    (SimpleGraph.toSubgraph (G := ⊤) (cycleFactor (2 * m + 1) m) le_top).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr fun x ↦
    ⟨partner m x, (leave_iff ..).mpr rfl, fun _ e ↦ ((leave_iff ..).mp e).symm⟩

private lemma spokes_odd (m : ℕ) (x : Fin (2 * m + 1)) (hx : x.val ≠ m) :
    ∃! r : Fin m, x.val = r.val ∨ x.val = r.val + (2 * m + 1 + 1) / 2 := by
  refine ⟨⟨if x.val < m then x.val else x.val - (m + 1), by split <;> omega⟩, ?_, ?_⟩
  · dsimp only; split <;> omega
  · intro s hit; apply Fin.ext; dsimp only; split <;> omega

private lemma pair_leave {m : ℕ} (x y : Fin (2 * m + 1)) (ne : x ≠ y) :
    (leave m).Adj (some x) (some y) ↔ (x + y).val = 2 * m := by
  change (x ≠ y ∧ (x + y).val / 2 = m) ↔ _
  have := (x + y).isLt; omega

/-- **Hamilton cycle decomposition with a perfect matching left over.** On $2m+2$ vertices
there is a perfect matching $M$ and there are $m$ spanning cycles. No edge of $M$ lies on
any of these cycles, and each other edge lies on exactly one of them. For $m=0$, the sole
edge is itself the perfect matching.

Source: A. Bahmanian and C. A. Rodger, *What are graph amalgamations?*,
[§2, Theorem 2.1, p. 4](https://arxiv.org/pdf/1710.03844v1#page=4), for the simple even-order
case of the decomposition with a 1-factor leave, attributed there to Walecki. The identification
of the leave with the final modular factor and the two-vertex case are verified here. -/
public theorem even_cycles_with_matching (m : ℕ) :
    ∃ M : (⊤ : SimpleGraph (Option (Fin (2 * m + 1)))).Subgraph, M.IsPerfectMatching ∧
      (∀ r : Fin m, Nonempty (cycleGraph (2 * m + 2) ≃g cycleFactor (2 * m + 1) r.val)) ∧
      (∀ x y, M.Adj x y → ∀ r : Fin m, ¬(cycleFactor (2 * m + 1) r.val).Adj x y) ∧
      ∀ x y, x ≠ y → ¬M.Adj x y → ∃! r : Fin m, (cycleFactor (2 * m + 1) r.val).Adj x y := by
  refine ⟨leave m, lastFactor_isPerfectMatching m,
    fun r => ⟨cycleIso (⟨r.val, by omega⟩ : Fin (2 * m + 1)) (by dsimp; omega)⟩, ?_, ?_⟩
  · rintro (_ | x) (_ | y) matched r hit
    · exact hit
    · have eq : (⟨m, by omega⟩ : Fin (2 * m + 1)) = y :=
        Option.some.inj ((leave_iff ..).mp matched)
      change y.val = r.val ∨ y.val = r.val + (2 * m + 1 + 1) / 2 at hit
      have := congrArg Fin.val eq; dsimp at this; omega
    · have eq : (⟨m, by omega⟩ : Fin (2 * m + 1)) = x :=
        Option.some.inj ((leave_iff ..).mp matched.symm)
      change x.val = r.val ∨ x.val = r.val + (2 * m + 1 + 1) / 2 at hit
      have := congrArg Fin.val eq; dsimp at this; omega
    · have ne : x ≠ y := fun eq => (leave m).adj_sub matched (congrArg some eq)
      have sum := (pair_leave x y ne).mp matched
      change x ≠ y ∧ (x + y).val / 2 = r.val at hit; omega
  · rintro (_ | x) (_ | y) ne left
    · exact (ne rfl).elim
    · apply spokes_odd; intro eq; apply left; apply (leave_iff ..).mpr; change some _ = some y
      congr 1; exact Fin.ext eq.symm
    · apply spokes_odd; intro eq; apply left; apply (leave_iff ..).mpr; simp [partner, eq]
    · have distinct : x ≠ y := fun eq => ne (congrArg some eq)
      have low := mt (pair_leave x y distinct).mpr left
      refine ⟨⟨(x + y).val / 2, by have := (x + y).isLt; omega⟩, ⟨distinct, rfl⟩, fun r h => ?_⟩
      exact Fin.ext h.2.symm

end Walecki

end SimpleGraph
