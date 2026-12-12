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

The Kekulé count of an unbranched catacondensed benzenoid chain is a product of `2 × 2`
transfer matrices, one per internal hexagon, chosen by linear or angular annelation; hence
`h + 1 ≤ K ≤ F_{h+2}`.

The hexagons of the chain are numbered from `0` (the page numbers them from `1`): the chain is
`H 0, …, H (h - 1)`, and the internal hexagons are `H i` for `1 ≤ i ≤ h - 2`. In the label
coordinates of `hexagonGraph`, the neighbours of a hexagon are obtained by adding `±(1, 0)`,
`±(0, 1)`, `±(1, 1)`, and opposite edges of a hexagon are shared with neighbours at opposite
offsets; so `H i` is linearly annelated exactly when `H (i + 1) - H i = H i - H (i - 1)`, and
angularly annelated otherwise (its two shared edges are then disjoint but not opposite).

Sources: M. Gordon and W. H. T. Davison, *Theory of Resonance Topology of Fully Aromatic
Hydrocarbons. I*, The Journal of Chemical Physics 20 (1952), 428–435,
https://doi.org/10.1063/1.1700437; S. J. Cyvin and I. Gutman, *Kekulé Structures in Benzenoid
Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- A benzenoid system is catacondensed when it has no internal vertex. -/
def IsCatacondensed (B : BenzenoidSystem) : Prop :=
  ∀ v : B.Vertex, ¬ B.IsInternal v

/-- `H 0, …, H (h - 1)`, with `h` the number of hexagons, is a numbering of the hexagons of `B`
exhibiting it as unbranched: it lists every hexagon exactly once, and `H i`, `H j` share an
edge exactly when `|i - j| = 1`. -/
def IsUnbranchedNumbering (B : BenzenoidSystem) (H : ℕ → ℤ × ℤ) : Prop :=
  (∀ s : ℤ × ℤ, s ∈ B.hexagons ↔ ∃ i < B.hexagons.card, H i = s) ∧
    (∀ i < B.hexagons.card, ∀ j < B.hexagons.card, H i = H j → i = j) ∧
    (∀ i < B.hexagons.card, ∀ j < B.hexagons.card,
      hexagonGraph.Adj (H i) (H j) ↔ (i + 1 = j ∨ j + 1 = i))

/-- The transfer matrix `L = [[1, 1], [0, 1]]` of a linearly annelated hexagon. -/
def linearTransfer : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 0, 1]

/-- The transfer matrix `A = [[1, 1], [1, 0]]` of an angularly annelated hexagon. -/
def angularTransfer : Matrix (Fin 2) (Fin 2) ℕ :=
  !![1, 1; 1, 0]

/-- The transfer matrix `M_i` of the hexagon `H i`: `L` when `H (i - 1)`, `H i`, `H (i + 1)`
are collinear (`H (i + 1) + H (i - 1) = 2 H i`, linear annelation) and `A` otherwise. -/
def annelationMatrix (H : ℕ → ℤ × ℤ) (i : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  if H (i + 1) + H (i - 1) = H i + H i then linearTransfer else angularTransfer

/-- The ordered product `M_m ⋯ M_2 M_1` of the transfer matrices of the hexagons
`H 1, …, H m`, with the highest index on the left; `transferProduct H 0` is the identity. -/
def transferProduct (H : ℕ → ℤ × ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℕ
  | 0 => 1
  | m + 1 => annelationMatrix H (m + 1) * transferProduct H m

/-- Gordon–Davison transfer-matrix theorem: for an unbranched catacondensed benzenoid with
`h` hexagons numbered `H 0, …, H (h - 1)`, `K(B) = 2` when `h = 1`, and for `h ≥ 2`
`K(B) = (1 1) M_{h-2} ⋯ M_1 (2 1)ᵀ` (one matrix per internal hexagon, highest index on the
left, the empty product being the identity when `h = 2`). In particular `K(B)` depends only on
the word in `L` and `A`. This is the page's formula with its `1`-based indices shifted by one.

Source: M. Gordon and W. H. T. Davison, The Journal of Chemical Physics 20 (1952), 428–435,
https://doi.org/10.1063/1.1700437; Cyvin and Gutman, *Kekulé Structures in Benzenoid
Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8. -/
public theorem_wanted gordonDavison_kekuleCount (B : BenzenoidSystem)
    (hcata : IsCatacondensed B) (H : ℕ → ℤ × ℤ) (hH : IsUnbranchedNumbering B H) :
    (B.hexagons.card = 1 → kekuleCount B.graph = 2) ∧
      (2 ≤ B.hexagons.card → kekuleCount B.graph =
        Matrix.mulVec (transferProduct H (B.hexagons.card - 2)) ![2, 1] 0 +
          Matrix.mulVec (transferProduct H (B.hexagons.card - 2)) ![2, 1] 1)

/-- Gordon–Davison bounds: an unbranched catacondensed benzenoid with `h` hexagons satisfies
`h + 1 ≤ K(B) ≤ F_{h+2}` (Fibonacci numbers with `F_1 = F_2 = 1`), so it has a Kekulé
structure; the lower bound is attained exactly when every internal hexagon is linearly
annelated (the acenes) and the upper bound exactly when every internal hexagon is angularly
annelated (the fibonacenes). For `h ≤ 2` there are no internal hexagons and both bounds hold
with equality.

Source: M. Gordon and W. H. T. Davison, The Journal of Chemical Physics 20 (1952), 428–435,
https://doi.org/10.1063/1.1700437; Cyvin and Gutman, *Kekulé Structures in Benzenoid
Hydrocarbons*, Springer, 1988, https://doi.org/10.1007/978-3-662-00892-8. -/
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
