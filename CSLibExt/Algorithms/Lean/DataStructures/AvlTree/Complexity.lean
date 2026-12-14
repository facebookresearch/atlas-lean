/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.AvlTree.Delete
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Fib.Basic

/-!
# AVL height and operation counts

The Fibonacci bound gives logarithmic height for balanced trees with correct caches.
The counted operations mirror the existing AVL definitions, including the two separate
successor traversals in deletion. Their return values equal the existing functions.

The unit operations are key comparisons (`<`), visits to nonempty nodes in recursive
traversals, inspection of nonempty heavy children/grandchildren in rebalancing, and
node rebuilds (`mkNode`). Every executed unit has its own tick. Cached height reads,
height comparisons and arithmetic, pattern discrimination, bindings, projections,
recursive calls themselves, and returning existing subtrees are free. A traversal visit
is entry into its nonempty recursion equation; empty cases cost zero. Repeated visits
in separate traversals are charged separately. Each actual `mkNode` costs one, so a
rotation charges all of its rebuilds. Local rebuilds have constant count in this model
because cached-height reads and arithmetic are free.
These are operation counts, not CPU time or FinTM2/Turing complexity.

## Provenance and scope

Adapted from the `avl-height-complexity` bank in formal-math,
commit `1dda058818107a00c5aa4bc928e7d8fb1f584027`, original module blob
`82a2fd2a79b2928e60f586ac6ca408eb189370a5` (Lean 4.34.1). Its Git trailer credits
Codex; that is preserved declared provenance, not independent runtime attestation.
This scoped Lean 4.35 adaptation retains the floor base-2 logarithmic height and counted-operation
API over the current AVL implementation. The optional golden-ratio power and real-logarithm
results from that bank are omitted; this is not a verbatim or full-bank import.
`Valid` in the current parent module includes `CacheCorrect`: its second and third
conjuncts supply the two premises of the logarithmic bounds. Erasure lets clients reuse
`valid_insert`, `valid_delete`, and the existing membership and inorder theorems directly.
-/

set_option autoImplicit false

universe u

@[expose] public section

namespace Cslib.Algorithms.Lean.AvlTree

variable {α : Type u}

/-- **Number of keys of an AVL tree.**
For a binary tree with cached heights (each node stores a natural number, its cached height, besides
its left subtree, key and right subtree), the size of $t$ is the number of nodes of the binary tree
obtained from $t$ by erasing its cached heights, that is, the number of nodes (keys) of $t$. The
cached height values play no role. -/
public def size (t : Tree α) : Nat := (toBinaryTree t).numNodes

/-- The empty tree has no keys. -/
@[simp] public theorem size_empty : size (.empty : Tree α) = 0 := rfl

/-- **Size node.**
For every cached height $h$, the number of keys of the AVL node with cache $h$, left subtree $l$,
key $x$ and right subtree $r$ is $\mathrm{size}(l) + \mathrm{size}(r) + 1$. -/
@[simp] public theorem size_node (h : Nat) (l : Tree α) (x : α) (r : Tree α) :
    size (.node h l x r) = size l + size r + 1 := rfl

/-- Rebuilding a node adds one key to its two children. -/
@[simp] public theorem size_mkNode (l : Tree α) (x : α) (r : Tree α) :
    size (mkNode l x r) = size l + size r + 1 := rfl

/-- **Correct height caches give the true height.**
Let $t$ be a binary tree with cached heights (each node stores a natural number, its cached height,
besides its left subtree, key and right subtree). Write $h(t)$ for the height cached at the root of
$t$, with $h$ of the empty tree equal to $0$. If its cached heights are correct (every node stores
$\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$, recursively), then $h(t)$ equals the
height of the binary tree obtained from $t$ by erasing its cached heights, where the empty binary
tree has height $0$ and a node has height one more than the larger of the heights of its two
subtrees. -/
public theorem height_eq_of_cacheCorrect {t : Tree α} (hc : CacheCorrect t) :
    height t = (toBinaryTree t).height := by
  induction t with
  | empty => rfl
  | node h l x r il ir =>
    rcases hc with ⟨hl, hr, hh⟩
    simpa only [height_node, toBinaryTree_node, BinaryTree.height, ← il hl, ← ir hr] using hh

private theorem fib_max_le {a b : Nat} (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    Nat.fib (max a b + 3) ≤ Nat.fib (a + 2) + Nat.fib (b + 2) := by
  wlog h : b ≤ a generalizing a b
  · simpa only [max_comm, Nat.add_comm] using this hba hab (by omega)
  rw [max_eq_left h]
  cases a with
  | zero =>
    have hb : b = 0 := by omega
    subst b
    decide
  | succ a =>
    rw [show a + 1 + 3 = (a + 2) + 2 by omega, Nat.fib_add_two]
    have hb' : Nat.fib (a + 2) ≤ Nat.fib (b + 2) := Nat.fib_mono (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

/-- **Fibonacci lower bound on the size of an AVL tree.**
Let $t$ be a binary tree with cached heights (each node stores a natural number, its cached height,
besides its left subtree, key and right subtree). Write $h(t)$ for the height cached at the root of
$t$, with $h$ of the empty tree equal to $0$. Suppose its cached heights are correct (every node
stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$, recursively) and it is balanced
(at every node the cached heights of the two subtrees differ by at most one). Let $n$ be the number
of keys of $t$ and let $F$ be the Fibonacci sequence with $F_0 = 0$, $F_1 = 1$ and $F_{m+2} =
F_{m+1} + F_m$. Then

$$F_{h(t) + 2} \le n + 1,$$

that is, $t$ has at least $F_{h(t)+2} - 1$ keys. -/
public theorem fib_le_size_succ {t : Tree α} (hc : CacheCorrect t) (hb : Balanced t) :
    Nat.fib (height t + 2) ≤ size t + 1 := by
  suffices ∀ n, ∀ t : Tree α, height t = n → CacheCorrect t → Balanced t →
      Nat.fib (height t + 2) ≤ size t + 1 from this (height t) t rfl hc hb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hc hb
    cases t with
    | empty => simp [size]
    | node cached l x r =>
      rcases hc with ⟨hl, hr, hh⟩
      rcases hb with ⟨bl, br, hab, hba⟩
      simp only [height_node] at ht hh
      have il := ih (height l) (by omega) l rfl hl bl
      have ir := ih (height r) (by omega) r rfl hr br
      have hf := fib_max_le hab hba
      simp only [size, toBinaryTree_node, BinaryTree.numNodes] at il ir ⊢
      rw [height_node, hh]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      omega

private theorem two_pow_le_fib (k : Nat) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hf := Nat.fib_mono (show 2 * k + 2 ≤ 2 * k + 3 by omega)
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, Nat.fib_add_two, pow_succ]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

/-- **Logarithmic height bound for AVL trees.**
Let $t$ be a binary tree with cached heights (each node stores a natural number, its cached height,
besides its left subtree, key and right subtree). Write $h(t)$ for the height cached at the root of
$t$, with $h$ of the empty tree equal to $0$. Suppose its cached heights are correct (every node
stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$, recursively) and it is balanced
(at every node the cached heights of the two subtrees differ by at most one). Let $n$ be the number
of keys of $t$. Then

$$h(t) \le 2 \lfloor \log_2 (n + 1) \rfloor + 1,$$

where $\lfloor \log_2 \cdot \rfloor$ is the natural-number base-2 logarithm rounded down. -/
public theorem height_le_log2 {t : Tree α} (hc : CacheCorrect t) (hb : Balanced t) :
    height t ≤ 2 * Nat.log2 (size t + 1) + 1 := by
  have hf := fib_le_size_succ hc hb
  have hp : 2 ^ (height t / 2) ≤ size t + 1 :=
    (two_pow_le_fib (height t / 2)).trans
      ((Nat.fib_mono (by omega)).trans hf)
  have hl : height t / 2 ≤ Nat.log2 (size t + 1) :=
    (Nat.le_log2 (by omega)).mpr hp
  omega

/-- **Counted AVL node rebuild.**
Write $h(t)$ for the height cached at the root of a binary tree $t$ with cached heights ($0$ for the
empty tree). For trees $L$, $R$ with cached heights and a key $k$, the counted node rebuild returns
the node with left subtree $L$, key $k$, right subtree $R$ and cached height $\max(h(L), h(R)) + 1$,
together with a cost of exactly $1$.

Discarding the cost gives the ordinary smart constructor on the same two subtrees and key. -/
public def mkNodeT (l : Tree α) (x : α) (r : Tree α) : TimeM Nat (Tree α) := do
  ✓ return mkNode l x r

/-- **Counted AVL rebalancing.**
For binary trees $l$, $r$ with cached heights and a key $x$, counted rebalancing returns a tree
together with a natural-number cost. Write $h(t)$ for the height cached at the root of $t$, with $h$
of the empty tree equal to $0$. Write $N(A, y, B)$ for the node with left subtree $A$, key $y$,
right subtree $B$ and cached height $\max(h(A), h(B)) + 1$; each such rebuild costs $1$. The cases
are those of AVL rebalancing:

- If $h(l) > h(r) + 1$ and $l$ is a node with left subtree $A$, key $y$ and right subtree $B$, one
unit is charged for inspecting $l$. If $h(B) \le h(A)$ the result is the single rotation $N(A, y,
N(B, x, r))$ (total cost $3$). Otherwise, if $B$ is a node with left subtree $B_1$, key $z$ and
right subtree $B_2$, one more unit is charged for inspecting $B$ and the result is the double
rotation $N(N(A, y, B_1), z, N(B_2, x, r))$ (total cost $5$); if $B$ is empty the result is $N(l, x,
r)$ (total cost $2$).
- Otherwise, if $h(r) > h(l) + 1$ and $r$ is a node with left subtree $A$, key $y$ and right subtree
$B$, symmetrically one unit is charged for inspecting $r$; the result is $N(N(l, x, A), y, B)$ when
$h(A) \le h(B)$ (total cost $3$), the double rotation $N(N(l, x, A_1), z, N(A_2, y, B))$ when $A$ is
a node with left subtree $A_1$, key $z$ and right subtree $A_2$ (total cost $5$), and $N(l, x, r)$
when $A$ is empty (total cost $2$).
- In every other case, including a heavy side that is empty, the result is $N(l, x, r)$ at cost $1$.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public def balanceT (l : Tree α) (x : α) (r : Tree α) : TimeM Nat (Tree α) :=
  if height r + 1 < height l then
    match l with
    | .node _ ll lx lr => do
        TimeM.tick 1 -- inspect the heavy child
        if height lr ≤ height ll then
          let nr ← mkNodeT lr x r
          mkNodeT ll lx nr
        else
          match lr with
          | .node _ lrl lrx lrr => do
              TimeM.tick 1 -- inspect the inner grandchild
              let nl ← mkNodeT ll lx lrl
              let nr ← mkNodeT lrr x r
              mkNodeT nl lrx nr
          | .empty => mkNodeT l x r
    | .empty => mkNodeT l x r
  else if height l + 1 < height r then
    match r with
    | .node _ rl rx rr => do
        TimeM.tick 1 -- inspect the heavy child
        if height rl ≤ height rr then
          let nl ← mkNodeT l x rl
          mkNodeT nl rx rr
        else
          match rl with
          | .node _ rll rlx rlr => do
              TimeM.tick 1 -- inspect the inner grandchild
              let nl ← mkNodeT l x rll
              let nr ← mkNodeT rlr rx rr
              mkNodeT nl rlx nr
          | .empty => mkNodeT l x r
    | .empty => mkNodeT l x r
  else mkNodeT l x r

/-- **Counted AVL search.**
Let the keys be linearly ordered and let $x$ be a key. Counted search for $x$ returns a Boolean
together with a natural-number cost. On the empty tree it returns false at cost $0$. At a node with
key $k$, left subtree $L$ and right subtree $R$, it charges $1$ for visiting the node and $1$ for
the comparison $x < k$; if $x < k$ it continues with counted search in $L$. Otherwise it charges $1$
more for the comparison $k < x$, continues with counted search in $R$ if $k < x$, and otherwise
returns true. Costs along the path are added, and cached heights are ignored. -/
public def containsT [LinearOrder α] (x : α) : Tree α → TimeM Nat Bool
  | .empty => pure false
  | .node _ l key r => do
      TimeM.tick 1 -- visit
      TimeM.tick 1 -- x < key
      if x < key then containsT x l
      else do
        TimeM.tick 1 -- key < x
        if key < x then containsT x r else pure true

/-- **Counted AVL insertion.**
Let the keys be linearly ordered and let $x$ be a key. Counted insertion of $x$ returns a tree
together with a natural-number cost. Into the empty tree it returns the node with key $x$, two empty
subtrees and cached height $1$, at cost $1$ (one node rebuild). At a node $t$ with key $k$, left
subtree $L$ and right subtree $R$, it charges $1$ for visiting the node and $1$ for the comparison
$x < k$. If $x < k$, counted insertion of $x$ into $L$ yields $L'$ and the result is counted
rebalancing of $L'$, $k$, $R$. Otherwise it charges $1$ more for the comparison $k < x$; if $k < x$,
counted insertion into $R$ yields $R'$ and the result is counted rebalancing of $L$, $k$, $R'$;
otherwise ($x = k$) it returns $t$ unchanged, at total cost $3$ for this node. The costs of the
recursive call and of the rebalancing are added.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public def insertT [LinearOrder α] (x : α) : Tree α → TimeM Nat (Tree α)
  | .empty => mkNodeT .empty x .empty
  | t@(.node _ l key r) => do
      TimeM.tick 1 -- visit
      TimeM.tick 1 -- x < key
      if x < key then
        let nl ← insertT x l
        balanceT nl key r
      else do
        TimeM.tick 1 -- key < x
        if key < x then
          let nr ← insertT x r
          balanceT l key nr
        else pure t

/-- **Counted leftmost-key search in an AVL tree.**
For a default key $d$ and a binary tree $t$ with cached heights, counted leftmost-key search returns
a key together with a natural-number cost. On the empty tree it returns $d$ at cost $0$. At a node
with left subtree $L$ and key $k$, it charges $1$ for visiting the node and continues with counted
leftmost-key search in $L$ with default $k$. So its cost is the number of nodes on the path from the
root that follows left children as far as possible, and for a nonempty tree it returns the key at
the end of that path. -/
public def minDT : α → Tree α → TimeM Nat α
  | default, .empty => pure default
  | _, .node _ l key _ => do
      ✓ minDT key l

/-- **Counted removal of the leftmost key of an AVL tree.**
For a binary tree $t$ with cached heights, counted removal of the leftmost key returns a tree
together with a natural-number cost. On the empty tree it returns the empty tree at cost $0$. At a
node with left subtree $L$, key $k$ and right subtree $R$, it charges $1$ for visiting the node; if
$L$ is empty it returns $R$ with no further cost, and otherwise counted removal of the leftmost key
of $L$ yields $L'$ and the result is counted rebalancing of $L'$, $k$, $R$, with both costs added.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public def eraseMinT : Tree α → TimeM Nat (Tree α)
  | .empty => pure .empty
  | .node _ l key r => do
      TimeM.tick 1 -- visit
      match l with
      | .empty => pure r
      | .node _ _ _ _ => do
          let nl ← eraseMinT l
          balanceT nl key r

/-- **Counted AVL deletion.**
Let the keys be linearly ordered and let $x$ be a key. Counted deletion of $x$ returns a tree
together with a natural-number cost. On the empty tree it returns the empty tree at cost $0$. At a
node with key $k$, left subtree $L$ and right subtree $R$, it charges $1$ for visiting the node and
$1$ for the comparison $x < k$. If $x < k$, counted deletion of $x$ from $L$ yields $L'$ and the
result is counted rebalancing of $L'$, $k$, $R$. Otherwise it charges $1$ more for the comparison $k
< x$; if $k < x$ it proceeds symmetrically in $R$. Otherwise ($x = k$) it returns $R$ if $L$ is
empty and $L$ if $R$ is empty, with no further cost; if both are nonempty, counted leftmost-key
search in $R$ with default $k$ yields $m$, counted removal of the leftmost key of $R$ yields $R''$,
and the result is counted rebalancing of $L$, $m$, $R''$. All costs are added, so the two traversals
of $R$ are charged separately.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public def eraseT [LinearOrder α] (x : α) : Tree α → TimeM Nat (Tree α)
  | .empty => pure .empty
  | .node _ l key r => do
      TimeM.tick 1 -- visit
      TimeM.tick 1 -- x < key
      if x < key then
        let nl ← eraseT x l
        balanceT nl key r
      else do
        TimeM.tick 1 -- key < x
        if key < x then
          let nr ← eraseT x r
          balanceT l key nr
        else
          match l, r with
          | .empty, _ => pure r
          | _, .empty => pure l
          | _, _ => do
              let successor ← minDT key r
              let nr ← eraseMinT r
              balanceT l successor nr

/-- Counted deletion under the existing alternative name. -/
public def deleteT [LinearOrder α] (x : α) (t : Tree α) : TimeM Nat (Tree α) :=
  eraseT x t

/-- Erasing the tick of a smart constructor recovers `mkNode`. -/
@[simp] public theorem ret_mkNodeT (l : Tree α) (x : α) (r : Tree α) :
    (mkNodeT l x r).ret = mkNode l x r := by
  simp [mkNodeT]

/-- **Counted rebalancing returns the AVL rebalanced tree.**
For all binary trees $l$, $r$ with cached heights and every key $x$, with no balance, cache or order
hypothesis, the tree returned by counted rebalancing of $l$, $x$, $r$ equals the AVL rebalancing
$\operatorname{balance}(l, x, r)$. -/
@[simp] public theorem ret_balanceT (l : Tree α) (x : α) (r : Tree α) :
    (balanceT l x r).ret = balance l x r := by
  by_cases hl : height r + 1 < height l
  · cases l with
    | empty => simp at hl
    | node h ll lx lr =>
      simp only [height_node] at hl
      by_cases hs : height lr ≤ height ll
      · simp [balanceT, balance, mkNodeT, hl, hs]
      · cases lr <;> simp only [height_node, height_empty] at hs <;>
          simp [balanceT, balance, mkNodeT, hl, hs]
  · by_cases hr : height l + 1 < height r
    · cases r with
      | empty => simp at hr
      | node h rl rx rr =>
        simp only [height_node] at hl hr
        by_cases hs : height rl ≤ height rr
        · simp [balanceT, balance, mkNodeT, hl, hr, hs]
        · cases rl <;> simp only [height_node, height_empty] at hs <;>
            simp [balanceT, balance, mkNodeT, hl, hr, hs]
    · simp [balanceT, balance, mkNodeT, hl, hr]

/-- **AVL rebalancing costs at most five units.**
For all binary trees $l$, $r$ with cached heights and every key $x$, with no balance, cache or order
hypothesis, the cost of counted rebalancing of $l$, $x$, $r$ is at most $5$.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_balanceT_le (l : Tree α) (x : α) (r : Tree α) :
    (balanceT l x r).time ≤ 5 := by
  by_cases hl : height r + 1 < height l
  · cases l with
    | empty => simp at hl
    | node h ll lx lr =>
      simp only [height_node] at hl
      by_cases hs : height lr ≤ height ll
      · simp [balanceT, mkNodeT, hl, hs]
      · cases lr <;> simp only [height_node, height_empty] at hs <;>
          simp [balanceT, mkNodeT, hl, hs]
  · by_cases hr : height l + 1 < height r
    · cases r with
      | empty => simp at hr
      | node h rl rx rr =>
        simp only [height_node] at hl hr
        by_cases hs : height rl ≤ height rr
        · simp [balanceT, mkNodeT, hl, hr, hs]
        · cases rl <;> simp only [height_node, height_empty] at hs <;>
            simp [balanceT, mkNodeT, hl, hr, hs]
    · simp [balanceT, mkNodeT, hl, hr]

/-- **Counted AVL search returns the search result.**
For a linearly ordered key type, every key $x$ and every binary tree $t$ with cached heights, the
Boolean returned by counted search for $x$ in $t$ equals the result of the AVL search for $x$ in
$t$. -/
@[simp] public theorem ret_containsT [LinearOrder α] (x : α) (t : Tree α) :
    (containsT x t).ret = contains x t := by
  induction t with
  | empty => simp [containsT, contains]
  | node h l key r il ir =>
    by_cases hlt : x < key <;> by_cases hgt : key < x <;>
      simp [containsT, contains, hlt, hgt, il, ir]

/-- **Counted AVL insertion returns the inserted tree.**
For a linearly ordered key type, every key $x$ and every binary tree $t$ with cached heights, the
tree returned by counted insertion of $x$ into $t$ equals the AVL insertion of $x$ into $t$, also
when $x$ is already a key of $t$. -/
@[simp] public theorem ret_insertT [LinearOrder α] (x : α) (t : Tree α) :
    (insertT x t).ret = insert x t := by
  induction t with
  | empty => simp [insertT, insert]
  | node h l key r il ir =>
    by_cases hlt : x < key <;> by_cases hgt : key < x <;>
      simp [insertT, insert, hlt, hgt, il, ir]

/-- **Counted leftmost-key search returns the leftmost key.**
For every default key $d$ and every binary tree $t$ with cached heights, the key returned by counted
leftmost-key search in $t$ with default $d$ equals the leftmost key of $t$ with default $d$ ($d$ for
the empty tree, and otherwise the key reached from the root by following left children as far as
possible). -/
@[simp] public theorem ret_minDT (default : α) (t : Tree α) :
    (minDT default t).ret = minD default t := by
  induction t generalizing default with
  | empty => simp [minDT, minD]
  | node h l key r il ir => simp [minDT, minD, il]

/-- **Counted leftmost-key removal returns the AVL result.**
For every binary tree $t$ with cached heights, the tree returned by counted removal of the leftmost
key of $t$ equals the tree obtained by removing the leftmost key of $t$ with AVL rebalancing on the
way back up. -/
@[simp] public theorem ret_eraseMinT (t : Tree α) :
    (eraseMinT t).ret = eraseMin t := by
  induction t with
  | empty => simp [eraseMinT, eraseMin]
  | node h l key r il ir =>
    rw [eraseMinT.eq_def, eraseMin.eq_def]
    cases l <;> simp only [TimeM.ret_bind, TimeM.ret_pure, ret_balanceT, il]

/-- **Counted AVL deletion returns the deleted tree.**
For a linearly ordered key type, every key $x$ and every binary tree $t$ with cached heights, the
tree returned by counted deletion of $x$ from $t$ equals the AVL deletion of $x$ from $t$, including
the case of a node with two children, which is replaced using the leftmost key of its right subtree
and that subtree with its leftmost key removed. -/
@[simp] public theorem ret_eraseT [LinearOrder α] (x : α) (t : Tree α) :
    (eraseT x t).ret = erase x t := by
  induction t with
  | empty => simp [eraseT, erase]
  | node h l key r il ir =>
    rw [eraseT.eq_def, erase.eq_def]
    simp only [TimeM.ret_bind]
    split
    · simp [il]
    · split
      · simp [ir]
      · cases l <;> cases r <;> simp [deleteMin]

/-- Erasing counted `delete` recovers the existing `delete`. -/
@[simp] public theorem ret_deleteT [LinearOrder α] (x : α) (t : Tree α) :
    (deleteT x t).ret = delete x t := ret_eraseT x t

/-- **AVL search costs at most three units per level.**
Let the keys be linearly ordered and let $t$ be a binary tree with cached heights (each node stores
a natural number, its cached height, besides its left subtree, key and right subtree). Write $h(t)$
for the height cached at the root of $t$, with $h$ of the empty tree equal to $0$. If its cached
heights are correct (every node stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$,
recursively), then for every key $x$ the cost of counted search for $x$ in $t$ is at most

$$3\,h(t),$$

one visit and at most two comparisons per node on the search path. No balance or order hypothesis is
needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_containsT_le [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) : (containsT x t).time ≤ 3 * height t := by
  induction t with
  | empty => simp [containsT]
  | node h l key r il ir =>
    rcases hc with ⟨hl, hr, hh⟩
    have bl := il hl
    have br := ir hr
    rw [containsT]
    simp only [TimeM.time_bind, TimeM.time_tick]
    split
    · simp only [height_node] at hh ⊢; omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      split <;> simp only [TimeM.time_pure, height_node] at * <;> omega

/-- **AVL insertion costs at most eight units per level plus one.**
Let the keys be linearly ordered and let $t$ be a binary tree with cached heights (each node stores
a natural number, its cached height, besides its left subtree, key and right subtree). Write $h(t)$
for the height cached at the root of $t$, with $h$ of the empty tree equal to $0$. If its cached
heights are correct (every node stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$,
recursively), then for every key $x$ the cost of counted insertion of $x$ into $t$ is at most

$$8\,h(t) + 1.$$

No balance or order hypothesis is needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_insertT_le [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) : (insertT x t).time ≤ 8 * height t + 1 := by
  induction t with
  | empty => simp [insertT, mkNodeT]
  | node h l key r il ir =>
    rcases hc with ⟨hl, hr, hh⟩
    have bl := il hl
    have br := ir hr
    have bbalL := time_balanceT_le (insertT x l).ret key r
    have bbalR := time_balanceT_le l key (insertT x r).ret
    rw [insertT]
    simp only [TimeM.time_bind, TimeM.time_tick]
    split
    · simp only [TimeM.time_bind, height_node] at *; omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      split <;> simp only [TimeM.time_bind, TimeM.time_pure, height_node] at * <;> omega

/-- **Leftmost-key search costs at most the height.**
Let $t$ be a binary tree with cached heights (each node stores a natural number, its cached height,
besides its left subtree, key and right subtree). Write $h(t)$ for the height cached at the root of
$t$, with $h$ of the empty tree equal to $0$. If its cached heights are correct (every node stores
$\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$, recursively), then for every default key
$d$ the cost of counted leftmost-key search in $t$ with default $d$, one unit per nonempty node
visited, is at most $h(t)$. -/
public theorem time_minDT_le (default : α) {t : Tree α} (hc : CacheCorrect t) :
    (minDT default t).time ≤ height t := by
  induction t generalizing default with
  | empty => simp [minDT]
  | node h l key r il ir =>
    rcases hc with ⟨hl, hr, hh⟩
    have bl := il key hl
    rw [minDT]
    simp only [TimeM.time_bind, TimeM.time_tick, height_node]
    omega

/-- **Removing the leftmost key costs at most six units per level.**
Let $t$ be a binary tree with cached heights (each node stores a natural number, its cached height,
besides its left subtree, key and right subtree). Write $h(t)$ for the height cached at the root of
$t$, with $h$ of the empty tree equal to $0$. If its cached heights are correct (every node stores
$\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$, recursively), then the cost of counted
removal of the leftmost key of $t$ is at most

$$6\,h(t).$$

No balance or order hypothesis is needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_eraseMinT_le {t : Tree α} (hc : CacheCorrect t) :
    (eraseMinT t).time ≤ 6 * height t := by
  induction t with
  | empty => simp [eraseMinT]
  | node h l key r il ir =>
    rcases hc with ⟨hl, hr, hh⟩
    have bl := il hl
    have bbal := time_balanceT_le (eraseMinT l).ret key r
    rw [eraseMinT.eq_def]
    simp only [TimeM.time_bind, TimeM.time_tick]
    cases l <;> simp only [TimeM.time_bind, TimeM.time_pure, height_node, height_empty] at *
      <;> omega

/-- **AVL deletion costs at most eight units per level.**
Let the keys be linearly ordered and let $t$ be a binary tree with cached heights (each node stores
a natural number, its cached height, besides its left subtree, key and right subtree). Write $h(t)$
for the height cached at the root of $t$, with $h$ of the empty tree equal to $0$. If its cached
heights are correct (every node stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and $r$,
recursively), then for every key $x$ the cost of counted deletion of $x$ from $t$ is at most

$$8\,h(t),$$

where the two traversals of the right subtree in the two-child case are charged separately. No
balance or order hypothesis is needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_eraseT_le [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) : (eraseT x t).time ≤ 8 * height t := by
  induction t with
  | empty => simp [eraseT]
  | node h l key r il ir =>
    rcases hc with ⟨hl, hr, hh⟩
    have bl := il hl
    have br := ir hr
    have bbalL := time_balanceT_le (eraseT x l).ret key r
    have bbalR := time_balanceT_le l key (eraseT x r).ret
    have bmin := time_minDT_le key hr
    have beraseMin := time_eraseMinT_le hr
    have bbalMin := time_balanceT_le l (minDT key r).ret (eraseMinT r).ret
    rw [eraseT.eq_def]
    simp only [TimeM.time_bind, TimeM.time_tick]
    split
    · simp only [TimeM.time_bind, height_node] at *; omega
    · simp only [TimeM.time_bind, TimeM.time_tick]
      split
      · simp only [TimeM.time_bind, height_node] at *; omega
      · cases l <;> cases r <;>
          simp only [TimeM.time_bind, TimeM.time_pure, height_node, height_empty] at * <;> omega

/-- The height bound also holds under the name `deleteT`. -/
public theorem time_deleteT_le [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) : (deleteT x t).time ≤ 8 * height t :=
  time_eraseT_le x hc

/-- **Logarithmic operation count for AVL search.**
Let the keys be linearly ordered and let $t$ be a binary tree with cached heights (each node stores
a natural number, its cached height, besides its left subtree, key and right subtree). Write $h(t)$
for the height cached at the root of $t$, with $h$ of the empty tree equal to $0$. Suppose its
cached heights are correct (every node stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and
$r$, recursively) and it is balanced (at every node the cached heights of the two subtrees differ by
at most one), and let $n$ be the number of keys of $t$. Then for every key $x$ the cost of counted
search for $x$ in $t$ is at most

$$6 \left( \lfloor \log_2 (n + 1) \rfloor + 1 \right),$$

where $\lfloor \log_2 \cdot \rfloor$ is the natural-number base-2 logarithm rounded down. No order
hypothesis is needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_containsT_le_log2 [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) (hb : Balanced t) :
    (containsT x t).time ≤ 6 * (Nat.log2 (size t + 1) + 1) := by
  have := time_containsT_le x hc
  have := height_le_log2 hc hb
  omega

/-- **Logarithmic operation count for AVL insertion.**
Let the keys be linearly ordered and let $t$ be a binary tree with cached heights (each node stores
a natural number, its cached height, besides its left subtree, key and right subtree). Write $h(t)$
for the height cached at the root of $t$, with $h$ of the empty tree equal to $0$. Suppose its
cached heights are correct (every node stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and
$r$, recursively) and it is balanced (at every node the cached heights of the two subtrees differ by
at most one), and let $n$ be the number of keys of $t$. Then for every key $x$ the cost of counted
insertion of $x$ into $t$ is at most

$$16 \left( \lfloor \log_2 (n + 1) \rfloor + 1 \right),$$

where $\lfloor \log_2 \cdot \rfloor$ is the natural-number base-2 logarithm rounded down. No order
hypothesis is needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_insertT_le_log2 [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) (hb : Balanced t) :
    (insertT x t).time ≤ 16 * (Nat.log2 (size t + 1) + 1) := by
  have := time_insertT_le x hc
  have := height_le_log2 hc hb
  omega

/-- **Logarithmic operation count for AVL deletion.**
Let the keys be linearly ordered and let $t$ be a binary tree with cached heights (each node stores
a natural number, its cached height, besides its left subtree, key and right subtree). Write $h(t)$
for the height cached at the root of $t$, with $h$ of the empty tree equal to $0$. Suppose its
cached heights are correct (every node stores $\max(h(\ell), h(r)) + 1$ for its subtrees $\ell$ and
$r$, recursively) and it is balanced (at every node the cached heights of the two subtrees differ by
at most one), and let $n$ be the number of keys of $t$. Then for every key $x$ the cost of counted
deletion of $x$ from $t$ (under the name delete) is at most

$$16 \left( \lfloor \log_2 (n + 1) \rfloor + 1 \right),$$

where $\lfloor \log_2 \cdot \rfloor$ is the natural-number base-2 logarithm rounded down. No order
hypothesis is needed.

In this operation-count model one unit is charged for each visit to a nonempty node in a recursive
traversal, each executed key comparison ($<$), each inspection of a nonempty heavy child or inner
grandchild during rebalancing, and each node rebuild; reading and comparing cached heights,
arithmetic on them, pattern matching, recursive calls themselves and returning existing subtrees
cost nothing. The count is not CPU time or Turing-machine time. -/
public theorem time_deleteT_le_log2 [LinearOrder α] (x : α) {t : Tree α}
    (hc : CacheCorrect t) (hb : Balanced t) :
    (deleteT x t).time ≤ 16 * (Nat.log2 (size t + 1) + 1) := by
  have := time_deleteT_le x hc
  have := height_le_log2 hc hb
  omega

end Cslib.Algorithms.Lean.AvlTree
