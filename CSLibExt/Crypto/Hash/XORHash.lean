/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# XOR-hash from a keyed function on position-tagged blocks

A keyed function `F : K → Fin L × B → Y` takes a key and a block tagged with its position among
`L` positions, and returns a value in an additive commutative monoid `Y`, such as the bit strings
`{0,1}^w` under bitwise XOR. The XOR-hash `xorHash F k m` of a message `m` of at most `L` blocks,
given as the list of its blocks, adds up the values `F k (j, m_j)` of its blocks tagged with
their positions. Position `j` (counting from `1`) is represented by `j - 1 : Fin L`. The empty
message hashes to `0`.

This is the part of the tag of Bellare, Guérin and Rogaway's XOR MACs that depends on the
message: their tag also adds the value of `F` at the seed or counter.

## References

* [M. Bellare, R. Guérin and P. Rogaway, *XOR MACs: New Methods for Message Authentication Using
  Finite Pseudorandom Functions* (§2, p. 6, and §4.1, Equation (1), p. 9)][bellare2005xor]
-/

@[expose] public section

namespace Cslib.Crypto.UniversalHashing

variable {K B Y : Type*} [AddCommMonoid Y] {L : ℕ}

/-- **XOR-hash from a keyed function on position-tagged blocks.** Let $K$ and $B$ be sets, let
$L \in \mathbb{N}$, and let $Y$ be an additive commutative monoid, whose addition is written
$\oplus$; the bit strings $\{0,1\}^w$ under bitwise XOR are one. Let $F$ be a keyed function that
maps a key $k \in K$ and a position-tagged block $(j, x) \in \{1, \dots, L\} \times B$ to
$F(k, (j, x)) \in Y$, where a position $j \in \{1, \dots, L\}$ is represented by
$j - 1 \in \{0, \dots, L - 1\}$. For a key $k \in K$ and a message $m = m_1 \| \cdots \| m_\ell$ of
$\ell \le L$ blocks $m_j \in B$, given as the list $(m_1, \dots, m_\ell)$, the XOR-hash of $m$ is
$$H_k(m) = F(k, (1, m_1)) \oplus \cdots \oplus F(k, (\ell, m_\ell)),$$
which is $0$ for the empty message ($\ell = 0$).

Source: the tag without its seed term of [M. Bellare, R. Guérin and P. Rogaway, *XOR MACs: New
Methods for Message Authentication Using Finite Pseudorandom Functions* (§2, p. 6, and §4.1,
Equation (1), p. 9)][bellare2005xor], stated there for a family of functions from $l$-bit strings
to bit strings of a fixed length, with blocks of $b \le l - 1$ bits, the tagged block $(j, m_j)$
encoded as the bit $1$ followed by the $(l - b - 1)$-bit binary representation of $j$ and by
$m_j$, and $\oplus$ the bitwise XOR. -/
def xorHash (F : K → Fin L × B → Y) (k : K) (m : {m : List B // m.length ≤ L}) : Y :=
  ∑ j : Fin m.1.length, F k (Fin.castLE m.2 j, m.1.get j)

end Cslib.Crypto.UniversalHashing
