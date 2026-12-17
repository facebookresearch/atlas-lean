/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Finite towers of radical adjunctions

A finite tower of radicals over a field $F$, inside a field extension $E$ of $F$: a chain of
intermediate fields $F = F_0 \subseteq F_1 \subseteq \cdots \subseteq F_m$, each obtained from
the previous one by adjoining one element some positive power of which lies in the previous
field.

## Main definitions

* `IntermediateField.RadicalTower`: a finite tower of radical adjunctions over `F` inside `E`.

## Implementation notes

* The fields of the tower are intermediate fields of `E/F`, indexed by `Fin (m + 1)`, and the
  steps are indexed by `Fin m` from $0$: step `j` goes from `K j.castSucc` to `K j.succ` by
  adjoining `u j` with exponent `n j`, which are the page's $u_{j+1}$ and $n_{j+1}$.
* The field $F_{j-1}(u_j)$ is written `IntermediateField.adjoin F (insert u K)`, the least
  intermediate field of `E/F` containing `K` and `u`; it equals the adjunction of `u` to `K`,
  viewed over `F`.
-/

@[expose] public section

namespace IntermediateField

/-- **Finite towers of radical adjunctions.** Fix fields $F \subseteq E$. A finite tower of
radicals over $F$ inside $E$ consists of a natural number $m$, intermediate fields
$F = F_0 \subseteq F_1 \subseteq \cdots \subseteq F_m$ lying between $F$ and $E$, together with,
for each $1 \le j \le m$, an element $u_j \in F_j$ and a positive integer $n_j$ such that

$$
F_j = F_{j-1}(u_j), \qquad u_j^{n_j} \in F_{j-1},
$$

where $F_{j-1}(u_j)$ denotes the least subfield of $E$ that contains $F_{j-1}$ and $u_j$. Each
step adjoins only the chosen element $u_j$: the field $F_j$ need not contain the other roots in
$E$ of $X^{n_j} - u_j^{n_j}$.

Source: [J. S. Milne, *Fields and Galois Theory* (proof of Theorem 5.34, condition (a),
p. 77)][milne2022fields], stated there for a tower of fields with $F_i = F_{i-1}[\alpha_i]$ and
$\alpha_i^{r_i} \in F_{i-1}$. -/
structure RadicalTower (F E : Type*) [Field F] [Field E] [Algebra F E] where
  /-- The number $m$ of steps of the tower. -/
  m : ℕ
  /-- The fields $F_0, \ldots, F_m$ of the tower. -/
  K : Fin (m + 1) → IntermediateField F E
  /-- The adjoined elements: `u j` is adjoined at step `j`, from `K j.castSucc` to `K j.succ`. -/
  u : Fin m → E
  /-- The exponents: `n j` is the exponent of step `j`. -/
  n : Fin m → ℕ
  /-- The tower starts at the base field: $F_0 = F$. -/
  K_zero : K 0 = ⊥
  /-- The element adjoined at each step lies in the field it reaches. -/
  u_mem : ∀ j, u j ∈ K j.succ
  /-- The exponent of each step is positive. -/
  n_pos : ∀ j, 0 < n j
  /-- Each step adjoins its element to the previous field: $F_j = F_{j-1}(u_j)$. -/
  K_succ : ∀ j, K j.succ = adjoin F (insert (u j) (K j.castSucc : Set E))
  /-- The power of each adjoined element by its exponent lies in the previous field. -/
  pow_mem : ∀ j, u j ^ n j ∈ K j.castSucc

end IntermediateField
