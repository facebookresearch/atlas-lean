/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Basic

/-!
# The generators and base relations of a finite presentation of Thompson's group `V`

We present Thompson's group `V` on six generators `x₀, x₁, t₀, t₁, u₀, u₁`. In the model on
Cantor space `x₀` maps the cones `00, 01, 1` to `0, 10, 11`, `t₀` swaps the cones `0` and `10`,
`u₀` swaps the cones `0` and `1`, and `x₁, t₁, u₁` act in the same way inside the cone `1`.
Conjugation by `x₀` shifts these elements further into the cone `1`; iterating it defines
families `x n`, `t n`, `u n` from the generators (`Gens.x`, `Gens.t`, `Gens.u`).

`Gens.basePairs` lists the thirty-four base relations as pairs of equal elements. The
multiplication convention is that of `Equiv.Perm`: `(f * g) p = f (g p)`.
-/

@[expose] public section

namespace ThompsonV

/-- Six elements of a type, named after the generators `x₀, x₁, t₀, t₁, u₀, u₁` of the
finite presentation of Thompson's group `V`. -/
structure Gens (G : Type*) where
  /-- The image of `x₀`. -/
  x0 : G
  /-- The image of `x₁`. -/
  x1 : G
  /-- The image of `t₀`. -/
  t0 : G
  /-- The image of `t₁`. -/
  t1 : G
  /-- The image of `u₀`. -/
  u0 : G
  /-- The image of `u₁`. -/
  u1 : G

namespace Gens

variable {G H : Type*} [Group G] [Group H]

/-- The sequence `a₀, a₁, c a₁ c⁻¹, c² a₁ c⁻², …`. -/
def shiftSeq (a0 a1 c : G) : ℕ → G
  | 0 => a0
  | 1 => a1
  | n + 2 => c * shiftSeq a0 a1 c (n + 1) * c⁻¹

theorem shiftSeq_map (f : G →* H) (a0 a1 c : G) :
    ∀ n, f (shiftSeq a0 a1 c n) = shiftSeq (f a0) (f a1) (f c) n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp only [shiftSeq, map_mul, map_inv, shiftSeq_map f a0 a1 c (n + 1)]

variable (g : Gens G)

/-- The family `x n`: `x 0 = x₀`, `x 1 = x₁` and `x (n + 2) = x₀ * x (n + 1) * x₀⁻¹`. -/
def x : ℕ → G := shiftSeq g.x0 g.x1 g.x0

/-- The family `t n`: `t 0 = t₀`, `t 1 = t₁` and `t (n + 2) = x₀ * t (n + 1) * x₀⁻¹`. -/
def t : ℕ → G := shiftSeq g.t0 g.t1 g.x0

/-- The family `u n`: `u 0 = u₀`, `u 1 = u₁` and `u (n + 2) = x₀ * u (n + 1) * x₀⁻¹`. -/
def u : ℕ → G := shiftSeq g.u0 g.u1 g.x0

/-- The element by which splitting leaf `i` of a code with `k` leaves acts on the right:
`(x i)⁻¹` when `i + 2 ≤ k`, and `1` for the last leaf `i = k - 1` (splitting the last leaf of the
right vine with `k` leaves gives the right vine with `k + 1` leaves). -/
def E (k i : ℕ) : G := if i + 2 ≤ k then (g.x i)⁻¹ else 1

/-- The image of six elements under a map. -/
def map (f : G →* H) : Gens H := ⟨f g.x0, f g.x1, f g.t0, f g.t1, f g.u0, f g.u1⟩

theorem x_map (f : G →* H) (n : ℕ) : (g.map f).x n = f (g.x n) :=
  (shiftSeq_map f _ _ _ n).symm

theorem t_map (f : G →* H) (n : ℕ) : (g.map f).t n = f (g.t n) :=
  (shiftSeq_map f _ _ _ n).symm

theorem u_map (f : G →* H) (n : ℕ) : (g.map f).u n = f (g.u n) :=
  (shiftSeq_map f _ _ _ n).symm

/-- The thirty-four base relations, as pairs of elements that the relation equates. With
`b = x₀⁻¹ x₁` they are: `b` commutes with `x 2, x 3, t 2, t 3, u 2, u 3`; `t 0, t 1, u 0, u 1`
are involutions; `(t 0 t 1)³ = (t 1 t 2)³ = (t 0 u 1)³ = (t 1 u 2)³ = 1`; `t 0` commutes with
`x 2, x 3, t 2, t 3, u 2, u 3`; `t 1` commutes with `x 3, x 4, t 3, t 4, u 3, u 4`; and for
`m = 0, 1`:
`(x (m+1))⁻¹ t m t (m+1) = t m (x m)⁻¹`, `t m u (m+1) = u m (x m)⁻¹`,
`(x m)⁻¹ t (m+1) t m = t m (x (m+1))⁻¹` and `(x m)⁻¹ u (m+1) t m = u m`.

This presentation is derived here: the relations are base cases of the families
`ThompsonV.Gens.Families`; compare the presentations of Thompson's group `V` in
J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
L'Enseignement Math. 42 (1996), Section 6. -/
def basePairs : List (G × G) :=
  let b := g.x0⁻¹ * g.x1
  let comm := fun a c : G => (a * c, c * a)
  [comm b (g.x 2), comm b (g.x 3),
    (g.t 0 ^ 2, 1), (g.t 1 ^ 2, 1), (g.u 0 ^ 2, 1), (g.u 1 ^ 2, 1),
    ((g.t 0 * g.t 1) ^ 3, 1), ((g.t 1 * g.t 2) ^ 3, 1),
    ((g.t 0 * g.u 1) ^ 3, 1), ((g.t 1 * g.u 2) ^ 3, 1),
    comm b (g.t 2), comm b (g.t 3), comm b (g.u 2), comm b (g.u 3),
    comm (g.x 2) (g.t 0), comm (g.x 3) (g.t 0), comm (g.x 3) (g.t 1), comm (g.x 4) (g.t 1),
    comm (g.t 0) (g.t 2), comm (g.t 0) (g.t 3), comm (g.t 1) (g.t 3), comm (g.t 1) (g.t 4),
    comm (g.t 0) (g.u 2), comm (g.t 0) (g.u 3), comm (g.t 1) (g.u 3), comm (g.t 1) (g.u 4),
    ((g.x 1)⁻¹ * g.t 0 * g.t 1, g.t 0 * (g.x 0)⁻¹),
    ((g.x 2)⁻¹ * g.t 1 * g.t 2, g.t 1 * (g.x 1)⁻¹),
    (g.t 0 * g.u 1, g.u 0 * (g.x 0)⁻¹),
    (g.t 1 * g.u 2, g.u 1 * (g.x 1)⁻¹),
    ((g.x 0)⁻¹ * g.t 1 * g.t 0, g.t 0 * (g.x 1)⁻¹),
    ((g.x 1)⁻¹ * g.t 2 * g.t 1, g.t 1 * (g.x 2)⁻¹),
    ((g.x 0)⁻¹ * g.u 1 * g.t 0, g.u 0),
    ((g.x 1)⁻¹ * g.u 2 * g.t 1, g.u 1)]

/-- The six elements satisfy the thirty-four base relations. -/
def BaseRels : Prop := ∀ p ∈ g.basePairs, p.1 = p.2

theorem basePairs_map (f : G →* H) :
    (g.map f).basePairs = g.basePairs.map (Prod.map f f) := by
  simp [basePairs, x_map, t_map, u_map, map_mul, map_inv, map_pow, map_one]
  simp [map]

theorem BaseRels.map {g : Gens G} (h : g.BaseRels) (f : G →* H) : (g.map f).BaseRels := by
  intro p hp
  rw [basePairs_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simp [h q hq]

/-- The relation families of the infinite presentation of Thompson's group `V` that the
proof of faithfulness uses. -/
structure Families : Prop where
  /-- `x j x n x j⁻¹ = x (n + 1)` for `j < n`. -/
  F : ∀ j n, j < n → g.x j * g.x n * (g.x j)⁻¹ = g.x (n + 1)
  /-- `t m ^ 2 = 1`. -/
  C1 : ∀ m, g.t m ^ 2 = 1
  /-- `u m ^ 2 = 1`. -/
  C2 : ∀ m, g.u m ^ 2 = 1
  /-- `(t m t (m + 1)) ^ 3 = 1`. -/
  C3 : ∀ m, (g.t m * g.t (m + 1)) ^ 3 = 1
  /-- `(t m u (m + 1)) ^ 3 = 1`. -/
  C4 : ∀ m, (g.t m * g.u (m + 1)) ^ 3 = 1
  /-- `t a` and `t b` commute for `a + 2 ≤ b`. -/
  C5 : ∀ a b, a + 2 ≤ b → g.t a * g.t b = g.t b * g.t a
  /-- `t a` and `u b` commute for `a + 2 ≤ b`. -/
  C6 : ∀ a b, a + 2 ≤ b → g.t a * g.u b = g.u b * g.t a
  /-- `x j t m x j⁻¹ = t (m + 1)` for `j < m`. -/
  N1 : ∀ j m, j < m → g.x j * g.t m * (g.x j)⁻¹ = g.t (m + 1)
  /-- `x j u m x j⁻¹ = u (m + 1)` for `j < m`. -/
  N2 : ∀ j m, j < m → g.x j * g.u m * (g.x j)⁻¹ = g.u (m + 1)
  /-- `x j` and `t m` commute for `m + 2 ≤ j`. -/
  N3 : ∀ m j, m + 2 ≤ j → g.x j * g.t m = g.t m * g.x j
  /-- `(x (m + 1))⁻¹ t m t (m + 1) = t m (x m)⁻¹`. -/
  N4 : ∀ m, (g.x (m + 1))⁻¹ * g.t m * g.t (m + 1) = g.t m * (g.x m)⁻¹
  /-- `t m u (m + 1) = u m (x m)⁻¹`. -/
  N5 : ∀ m, g.t m * g.u (m + 1) = g.u m * (g.x m)⁻¹
  /-- `(x m)⁻¹ t (m + 1) t m = t m (x (m + 1))⁻¹`. -/
  N6 : ∀ m, (g.x m)⁻¹ * g.t (m + 1) * g.t m = g.t m * (g.x (m + 1))⁻¹
  /-- `(x m)⁻¹ u (m + 1) t m = u m`. -/
  N7 : ∀ m, (g.x m)⁻¹ * g.u (m + 1) * g.t m = g.u m

end Gens

end ThompsonV
