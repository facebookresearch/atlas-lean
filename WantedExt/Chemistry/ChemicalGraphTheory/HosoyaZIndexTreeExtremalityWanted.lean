/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.ChemicalGraphTheory.GraphInvariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Hosoya's $Z$-index tree extremality theorem

Among trees with $n$ vertices, the Hosoya index, the number of matchings with the empty one
included, is minimized by the star, with value $n$, and maximized by the path, with value the
Fibonacci number $F_{n+1}$; for $n \ge 4$ only these trees attain the bounds.
-/

@[expose] public section

open Domains.Chemistry.ChemicalGraphTheory

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Hosoya index of the star.** For every vertex $r$ of the vertex set $\{0, \dots, n - 1\}$,
so that $n \ge 1$, the star $K_{1,n-1}$ with centre $r$ has Hosoya index $Z(K_{1,n-1}) = n$.

Source: I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer,
1986, https://doi.org/10.1007/978-3-642-70982-1 (not read; unverified). -/
public theorem_wanted hosoyaMatchingIndex_starGraph (n : ℕ) (r : Fin n) :
    hosoyaMatchingIndex (SimpleGraph.starGraph r) = n

/-- **Hosoya index of the path.** The path $P_n$ on the vertices $0, \dots, n - 1$, in which
$i$ is adjacent to $i + 1$, has Hosoya index $Z(P_n) = F_{n+1}$, where $F_0 = 0$, $F_1 = 1$ and
$F_{j+2} = F_{j+1} + F_j$ are the Fibonacci numbers.

Source: H. Hosoya, *Topological index. A newly proposed quantity characterizing the topological
nature of structural isomers of saturated hydrocarbons*, Bulletin of the Chemical Society of
Japan 44(9) (1971) 2332–2339, https://doi.org/10.1246/bcsj.44.2332 (not read; unverified). -/
public theorem_wanted hosoyaMatchingIndex_pathGraph (n : ℕ) :
    hosoyaMatchingIndex (SimpleGraph.pathGraph n) = Nat.fib (n + 1)

/-- **Hosoya's $Z$-index tree extremality theorem.** For every tree $T$ on the vertex set
$\{0, \dots, n - 1\}$, so that $n \ge 1$,

$$n \le Z(T) \le F_{n+1},$$

where $Z$ is the Hosoya index, the number of matchings of $T$ with the empty one included, and
$F_{n+1}$ is the Fibonacci number with $F_0 = 0$ and $F_1 = 1$. For $n \ge 4$, equality on the
left holds if and only if $T$ is isomorphic to a star $K_{1,n-1}$, and equality on the right if
and only if $T$ is isomorphic to the path $P_n$ on $0, \dots, n - 1$. For $n \le 3$, $T$ is
isomorphic both to a star $K_{1,n-1}$ and to $P_n$, and both bounds are equalities.

Source: H. Hosoya, *Topological index. A newly proposed quantity characterizing the topological
nature of structural isomers of saturated hydrocarbons*, Bulletin of the Chemical Society of
Japan 44(9) (1971) 2332–2339, https://doi.org/10.1246/bcsj.44.2332 (not read; unverified);
I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1 (not read; unverified). -/
public theorem_wanted extremal_hosoyaMatchingIndex_of_isTree (n : ℕ) (T : SimpleGraph (Fin n))
    [DecidableRel T.Adj] (hT : T.IsTree) :
    n ≤ hosoyaMatchingIndex T ∧ hosoyaMatchingIndex T ≤ Nat.fib (n + 1) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = n ↔
        ∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c))) ∧
      (4 ≤ n → (hosoyaMatchingIndex T = Nat.fib (n + 1) ↔
        Nonempty (T ≃g SimpleGraph.pathGraph n))) ∧
      (n ≤ 3 → (∃ c : Fin n, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
        Nonempty (T ≃g SimpleGraph.pathGraph n) ∧
        hosoyaMatchingIndex T = n ∧ hosoyaMatchingIndex T = Nat.fib (n + 1))

end WantedExt.Chemistry.ChemicalGraphTheory
