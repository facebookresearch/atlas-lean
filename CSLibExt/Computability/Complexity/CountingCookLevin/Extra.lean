/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CookLevin.Family

/-!
# Counting Cook–Levin: the uniqueness clauses

The tableau formula of the Cook–Levin reduction forces the variables of the true run to be true
but leaves the other variables free. This file specifies the extra clauses that make the true run
the only satisfying assignment: negative two-literal clauses inside every one-hot block of every
row (the (label, state) codes, the situation variables and each cell), negative unit clauses on
the situation variables of row $0$, and negative unit clauses on the empty-cell variables of the
certificate depths, which force certificates of full length.

* `negPair`, `negUnit`: the two clause shapes.
* `blockPairs`: all negative pair clauses inside one block.
* `rowPairs`, `sitUnits`, `certUnits`, `extra`: the whole family.
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin

open Cslib.Complexity.DenseSAT Cslib.Complexity.CookLevin

/-- **Negative pair clause.** For $V, p, q \in \mathbb{N}$, the dense clause over $V$ variables
$\lnot x_p \lor \lnot x_q$. -/
def negPair (V p q : ℕ) : Clause := Family.denseClause V [(p, false), (q, false)]

/-- **Negative unit clause.** For $V, p \in \mathbb{N}$, the dense clause over $V$ variables
$\lnot x_p$. -/
def negUnit (V p : ℕ) : Clause := Family.denseClause V [(p, false)]

/-- **Pair clauses of a block.** For $V, b, z \in \mathbb{N}$, the list, for $i = 0, \dots,
z^2 - 1$ in order, of the negative pair clause over $V$ variables
$\lnot x_{b + \lfloor i / z \rfloor} \lor \lnot x_{b + (i \bmod z)}$ when
$\lfloor i / z \rfloor < i \bmod z$, and of no clause otherwise. Together the clauses say that at
most one of the variables $x_b, \dots, x_{b + z - 1}$ is true. -/
def blockPairs (V b z : ℕ) : CNF :=
  (List.range (z * z)).flatMap fun i =>
    if i / z < i % z then [negPair V (b + i / z) (b + i % z)] else []

section Spec

variable (L : Family.Layout) (A0 : ℕ)

/-- **Pair clauses of a row.** Let $L$ be a layout with label/state block size $A$, $K$ stacks and
$g$ symbol codes, and let $A_0, T, H, t \in \mathbb{N}$. Write $W = A + K H g$ for the row width
and $V = (T + 1) W$. The pair clauses of row $t$ are, in this order, the pair clauses over $V$
variables of the block of $A_0$ variables starting at $t W$, of the block of $A - A_0$ variables
starting at $t W + A_0$, and, for $b = 0, \dots, K H - 1$, of the block of $g$ variables starting
at $t W + A + b g$. -/
def rowPairs (T H t : ℕ) : CNF :=
  blockPairs (L.numVars T H) (L.xIdx H t 0) A0 ++
    (blockPairs (L.numVars T H) (L.xIdx H t A0) (L.A - A0) ++
      (List.range (L.KK * H)).flatMap fun b =>
        blockPairs (L.numVars T H) (L.xIdx H t (L.A + b * L.g)) L.g)

/-- **Situation units of row $0$.** Let $L$ be a layout with label/state block size $A$ and let
$A_0, T, H \in \mathbb{N}$. For $i = 0, \dots, A - A_0 - 1$ in order, the negative unit clause over
the $(T + 1) W$ variables of $L$ (where $W$ is the row width at height $H$) on the variable
$A_0 + i$ of row $0$. -/
def sitUnits (T H : ℕ) : CNF :=
  (List.range (L.A - A0)).map fun i => negUnit (L.numVars T H) (L.xIdx H 0 (A0 + i))

/-- **Certificate units.** Let $L$ be a layout and $k_0, T, H, n_x, p_n \in \mathbb{N}$. For
$i = 0, \dots, p_n - 1$ in order, the negative unit clause over the $(T + 1) W$ variables of $L$
(where $W$ is the row width at height $H$) on the cell variable of row $0$, stack $k_0$, depth
$n_x + i$ and symbol code $0$ (the empty cell). -/
def certUnits (k0 T H nx pn : ℕ) : CNF :=
  (List.range pn).map fun i => negUnit (L.numVars T H) (L.cIdx H 0 k0 (nx + i) 0)

/-- **The uniqueness clauses.** Let $L$ be a layout and $A_0, k_0, T, H, n_x, p_n \in
\mathbb{N}$. The family is the concatenation of the pair clauses of rows $0, \dots, T$ (in
order), the situation units of row $0$, and the certificate units for $k_0$, $n_x$ and $p_n$. -/
def extra (k0 T H nx pn : ℕ) : CNF :=
  (List.range (T + 1)).flatMap (rowPairs L A0 T H) ++
    (sitUnits L A0 T H ++ certUnits L k0 T H nx pn)

end Spec

/-! ## Membership and clause length -/

theorem mem_blockPairs {V b z a c : ℕ} (hac : a < c) (hc : c < z) :
    negPair V (b + a) (b + c) ∈ blockPairs V b z := by
  unfold blockPairs
  refine List.mem_flatMap.2 ⟨a * z + c, List.mem_range.2 ?_, ?_⟩
  · have : a * z + c < (a + 1) * z := by rw [Nat.add_one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  · have hz : 0 < z := by omega
    have h1 : (a * z + c) / z = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt hc, Nat.zero_add]
    have h2 : (a * z + c) % z = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    rw [h1, h2, ite_eq_left hac]
    exact List.mem_singleton.2 rfl

theorem denseClause_length (V : ℕ) (ls : List (ℕ × Bool)) :
    (Family.denseClause V ls).length = V := by
  simp [Family.denseClause]

theorem blockPairs_length {V b z : ℕ} : ∀ c ∈ blockPairs V b z, c.length = V := by
  intro c hc
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hc
  split_ifs at hi
  · rw [List.mem_singleton.1 hi]; exact denseClause_length _ _
  · simp at hi

theorem extra_length (L : Family.Layout) (A0 k0 T H nx pn : ℕ) :
    ∀ c ∈ extra L A0 k0 T H nx pn, c.length = L.numVars T H := by
  intro c hc
  simp only [extra, rowPairs, sitUnits, certUnits, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_range] at hc
  rcases hc with ⟨t, -, (h | h | ⟨b, -, h⟩)⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact blockPairs_length c h
  · exact blockPairs_length c h
  · exact blockPairs_length c h
  · exact denseClause_length _ _
  · exact denseClause_length _ _

end Cslib.Complexity.CountingCookLevin
