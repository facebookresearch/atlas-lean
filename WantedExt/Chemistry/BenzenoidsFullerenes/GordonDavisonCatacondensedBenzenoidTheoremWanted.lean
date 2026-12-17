/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Gordon–Davison transfer-matrix theorem for catacondensed benzenoids

The Kekulé count of an unbranched catacondensed benzenoid chain is a product of $2 \times 2$
transfer matrices, one per internal hexagon, chosen by linear or angular annelation; hence
$h + 1 \le K \le F_{h+2}$.

The hexagons of a chain with $h$ hexagons are numbered $H_0, \dots, H_{h-1}$, and the internal
hexagons are $H_i$ for $1 \le i \le h - 2$; the hexagon $H_i$ counts as linearly annelated when
$H_{i+1} + H_{i-1} = 2 H_i$ for the hexagon labels, and as angularly annelated otherwise.

## References

M. Gordon and W. H. T. Davison, *Theory of Resonance Topology of Fully Aromatic Hydrocarbons. I*,
The Journal of Chemical Physics 20 (1952), 428–435, https://doi.org/10.1063/1.1700437 (not read;
unverified); S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture
Notes in Chemistry 46, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8 (not read;
unverified).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- A benzenoid system is catacondensed when it has no internal vertex.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 2, pp. 8–23, and Ch. 6, pp. 59–82 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8. -/
def IsCatacondensed (B : BenzenoidSystem) : Prop :=
  ∀ v : B.Vertex, ¬ B.IsInternal v

/-- A sequence $H_0, H_1, \dots$ of hexagon labels numbers a benzenoid system with $h$ hexagons as
an unbranched chain when $H_0, \dots, H_{h-1}$ lists every hexagon of the system exactly once and,
for $i, j < h$, the labels $H_i$ and $H_j$ are adjacent in the dual triangular lattice exactly
when $\lvert i - j\rvert = 1$.

Source: S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid Hydrocarbons*, Lecture Notes in
Chemistry 46, Springer, 1988, Ch. 6, pp. 59–82 (not read; unverified),
https://doi.org/10.1007/978-3-662-00892-8, for unbranched catacondensed benzenoids. -/
def IsUnbranchedNumbering (B : BenzenoidSystem) (H : ℕ → ℤ × ℤ) : Prop :=
  (∀ s : ℤ × ℤ, s ∈ B.hexagons ↔ ∃ i < B.hexagons.card, H i = s) ∧
    (∀ i < B.hexagons.card, ∀ j < B.hexagons.card, H i = H j → i = j) ∧
    (∀ i < B.hexagons.card, ∀ j < B.hexagons.card,
      hexagonGraph.Adj (H i) (H j) ↔ (i + 1 = j ∨ j + 1 = i))

/-- Gordon–Davison transfer-matrix theorem: let $B$ be a catacondensed benzenoid system with $h$
hexagons numbered $H_0, \dots, H_{h-1}$ as an unbranched chain. Then $K(B) = 2$ when $h = 1$, and
for $h \ge 2$

$$K(B) = \begin{pmatrix} 1 & 1 \end{pmatrix} M_{h-2} \cdots M_1 \begin{pmatrix} 2 \\ 1
\end{pmatrix},$$

where $M_i$ is $\mathsf L = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ when
$H_{i+1} + H_{i-1} = 2 H_i$ and $\mathsf A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$
otherwise, and the empty product, for $h = 2$, is the identity matrix.

Source: M. Gordon and W. H. T. Davison, *Theory of Resonance Topology of Fully Aromatic
Hydrocarbons. I*, The Journal of Chemical Physics 20 (1952), 428–435,
https://doi.org/10.1063/1.1700437 (not read; unverified); S. J. Cyvin and I. Gutman, *Kekulé
Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry 46, Springer, 1988, Ch. 6,
pp. 59–82 (not read; unverified), https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gordonDavison_kekuleCount (B : BenzenoidSystem)
    (hcata : IsCatacondensed B) (H : ℕ → ℤ × ℤ) (hH : IsUnbranchedNumbering B H) :
    (B.hexagons.card = 1 → kekuleCount B.graph = 2) ∧
      (2 ≤ B.hexagons.card → kekuleCount B.graph =
        Matrix.mulVec (transferProduct H (B.hexagons.card - 2)) ![2, 1] 0 +
          Matrix.mulVec (transferProduct H (B.hexagons.card - 2)) ![2, 1] 1)

/-- Gordon–Davison bounds: let $B$ be a catacondensed benzenoid system with $h$ hexagons numbered
$H_0, \dots, H_{h-1}$ as an unbranched chain. Then $K(B) > 0$ and $h + 1 \le K(B) \le F_{h+2}$,
with the Fibonacci numbers $F_0 = 0$, $F_1 = F_2 = 1$; moreover $K(B) = h + 1$ exactly when
$H_{i+1} + H_{i-1} = 2 H_i$ for every $1 \le i \le h - 2$, and $K(B) = F_{h+2}$ exactly when
$H_{i+1} + H_{i-1} \ne 2 H_i$ for every $1 \le i \le h - 2$.

Source: M. Gordon and W. H. T. Davison, *Theory of Resonance Topology of Fully Aromatic
Hydrocarbons. I*, The Journal of Chemical Physics 20 (1952), 428–435,
https://doi.org/10.1063/1.1700437 (not read; unverified); S. J. Cyvin and I. Gutman, *Kekulé
Structures in Benzenoid Hydrocarbons*, Lecture Notes in Chemistry 46, Springer, 1988, Ch. 6,
pp. 59–82 (not read; unverified), https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gordonDavison_bounds (B : BenzenoidSystem)
    (hcata : IsCatacondensed B) (H : ℕ → ℤ × ℤ) (hH : IsUnbranchedNumbering B H) :
    0 < kekuleCount B.graph ∧
      B.hexagons.card + 1 ≤ kekuleCount B.graph ∧
      kekuleCount B.graph ≤ Nat.fib (B.hexagons.card + 2) ∧
      (kekuleCount B.graph = B.hexagons.card + 1 ↔
        ∀ i : ℕ, 1 ≤ i → i + 2 ≤ B.hexagons.card → H (i + 1) + H (i - 1) = H i + H i) ∧
      (kekuleCount B.graph = Nat.fib (B.hexagons.card + 2) ↔
        ∀ i : ℕ, 1 ≤ i → i + 2 ≤ B.hexagons.card → H (i + 1) + H (i - 1) ≠ H i + H i)

end WantedExt.Chemistry.BenzenoidsFullerenes
