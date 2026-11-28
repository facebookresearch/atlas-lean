/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Nontransferable-utility cooperative games

Feasibility for a coalition depends only on its members' utilities. The core on a finite player
set consists of grand-coalition feasible allocations that no nonempty coalition can strictly
improve for all of its members. A game is balanced when the feasible sets for a balanced
collection of nonempty coalitions intersect only in grand-coalition feasible allocations.

The model only imposes the cylinder condition, not the regularity hypotheses used to prove
nonemptiness of the core. A transferable-utility `CoopGame` gives an NTU game by putting an upper
bound on the sum of utilities in each coalition.

## References

* Herbert E. Scarf, "The Core of an N Person Game", *Econometrica* 35(1) (1967), pp. 50–69,
  pp. 50–51 (feasible sets and the core).
* Lloyd S. Shapley, "On Balanced Games Without Side Payments", in *Mathematical Programming*,
  Academic Press (1973), pp. 261–290, §2 (cylinders and the TU half-spaces) and §3,
  (3.1)–(3.2) (balanced sets and games).
-/

public section

namespace MathlibExt.GameTheory

open Finset
open ShapleyValue ApproximateCore

/-- **Nontransferable-utility cooperative game.** For each finite coalition `S` of players, `V(S)`
is a set of real utility vectors on the whole player type. It is a cylinder: vectors agreeing on
`S` are either both feasible or both infeasible for `S`. In particular `V(∅)` is either empty or
the entire space. No nonemptiness, comprehensiveness, or topological conditions are imposed.
On a finite player type this supplies the feasible sets for the core and balancedness below.
See Scarf, "The Core of an N Person Game", pp. 50–51, and Shapley,
"On Balanced Games Without Side Payments", §2, (2.2). -/
structure NTUGame (Player : Type*) where
  /-- The set of full utility vectors feasible for a coalition. -/
  feasible : Finset Player → Set (Player → ℝ)
  /-- Agreement on a coalition's coordinates preserves feasibility in both directions. -/
  cylinder : ∀ {S x y}, (∀ i ∈ S, x i = y i) → (x ∈ feasible S ↔ y ∈ feasible S)

namespace NTUGame

variable {Player : Type*}

/- The public constructor installs the supplied feasibility family unchanged. -/
theorem mem_feasible_mk {V : Finset Player → Set (Player → ℝ)}
    {h : ∀ {S x y}, (∀ i ∈ S, x i = y i) → (x ∈ V S ↔ y ∈ V S)}
    {S : Finset Player} {x : Player → ℝ} :
    x ∈ (NTUGame.mk V h).feasible S ↔ x ∈ V S := Iff.rfl

variable {G : NTUGame Player} {S : Finset Player} {x : Player → ℝ}

/-- **Coalition blocking.** A coalition `S` blocks `x` when it is nonempty and a vector feasible
for `S` gives every member strictly more utility than `x` does. Nonmembers' utilities are not
compared, and `x` need not itself be feasible. See Scarf, "The Core of an N Person Game",
pp. 50–51. -/
def Blocks (G : NTUGame Player) (S : Finset Player) (x : Player → ℝ) : Prop :=
  S.Nonempty ∧ ∃ y ∈ G.feasible S, ∀ i ∈ S, x i < y i

/-- **Blocking by a nonempty coalition.** A known nonempty coalition blocks exactly when it has
a feasible vector strictly improving every member's utility. -/
theorem blocks_iff_of_nonempty (hS : S.Nonempty) :
    G.Blocks S x ↔ ∃ y ∈ G.feasible S, ∀ i ∈ S, x i < y i :=
  ⟨fun h => h.2, fun h => ⟨hS, h⟩⟩

/-- **The empty coalition never blocks.** This holds even when all vectors are feasible for it. -/
@[simp] theorem not_blocks_empty : ¬ G.Blocks ∅ x := fun h =>
  Finset.not_nonempty_empty h.1

variable [Fintype Player]

/-- **Core of a nontransferable-utility game.** For a finite player type `A`, the core contains
exactly the full utility vectors feasible for the grand coalition `A` and not blocked by any
nonempty coalition, including `A` itself when it is nonempty. With no players, the core is
`V(∅)`. See Scarf, "The Core of an N Person Game", pp. 50–51. -/
def core (G : NTUGame Player) : Set (Player → ℝ) :=
  {x | x ∈ G.feasible univ ∧ ∀ S, ¬ G.Blocks S x}

/-- **Core membership by comparison of utilities.** On a finite player type, `x` lies in the
core exactly when it is feasible for the grand coalition and every feasible alternative of each
nonempty coalition fails to improve the utility of at least one member strictly. -/
theorem mem_core_iff : x ∈ G.core ↔ x ∈ G.feasible univ ∧
    ∀ S : Finset Player, S.Nonempty → ∀ y ∈ G.feasible S, ∃ i ∈ S, y i ≤ x i := by
  classical
  constructor
  · rintro ⟨hx, hblock⟩
    refine ⟨hx, fun S hS y hy => ?_⟩
    by_contra! hxy
    exact hblock S ⟨hS, y, hy, hxy⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rintro S ⟨hS, y, hy, hxy⟩
    obtain ⟨i, hi, hle⟩ := h S hS y hy
    exact (hxy i hi).not_ge hle

variable [DecidableEq Player]

/-- **Balanced nontransferable-utility game.** On a finite player type, take any collection `B`
of nonempty coalitions with nonnegative real weights such that the weights of its coalitions
containing each player sum to `1`. The intersection of the feasible sets for `B` must be
contained in the feasible set for the grand coalition. Zero weights are allowed as in Shapley,
"On Balanced Games Without Side Payments", §3, (3.1)–(3.2): requiring strictly positive weights
on `B` gives the same game condition by discarding zero-weight coalitions. When there are no
players, the empty collection tests inclusion of the whole space in `V(∅)`. -/
def IsBalanced (G : NTUGame Player) : Prop :=
  ∀ (B : Finset (Finset Player)) (w : Finset Player → ℝ),
    ∅ ∉ B → (∀ S ∈ B, 0 ≤ w S) → (∀ i, ∑ S ∈ B.filter (i ∈ ·), w S = 1) →
      (⋂ S ∈ B, G.feasible S) ⊆ G.feasible univ

/-- **Balancedness by pointwise feasibility.** On a finite player type, a game is balanced if
and only if a utility vector feasible for each coalition of any balanced collection (nonempty
coalitions with nonnegative weights covering each player with weight one) is grand-coalition
feasible. -/
theorem isBalanced_iff : G.IsBalanced ↔
    ∀ (B : Finset (Finset Player)) (w : Finset Player → ℝ),
      ∅ ∉ B → (∀ S ∈ B, 0 ≤ w S) → (∀ i, ∑ S ∈ B.filter (i ∈ ·), w S = 1) →
        ∀ x, (∀ S ∈ B, x ∈ G.feasible S) → x ∈ G.feasible univ := by
  simp only [IsBalanced, Set.subset_def, Set.mem_iInter]

end NTUGame

namespace ShapleyValue.CoopGame

variable {Player : Type*}

/-- **Transferable utility as an NTU game.** A utility vector is feasible for a finite coalition
`S` when its sum over `S` is at most the worth of `S`. All vectors are feasible for the empty
coalition because its worth and the empty sum are both zero. This is the feasible half-space
version of the TU specialization in Shapley, "On Balanced Games Without Side Payments", §2. -/
def toNTUGame (v : CoopGame Player) : NTUGame Player where
  feasible S := {x | ∑ i ∈ S, x i ≤ v.charFun (S : Set Player)}
  cylinder h := by
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sum_congr rfl h]

/- Feasibility in the TU embedding is tested by the coalition's sum bound. -/
theorem mem_feasible_toNTUGame {v : CoopGame Player} {S : Finset Player} {x : Player → ℝ} :
    x ∈ v.toNTUGame.feasible S ↔ ∑ i ∈ S, x i ≤ v.charFun (S : Set Player) := Iff.rfl

/-- **Blocking in a transferable-utility game.** A nonempty finite coalition can strictly improve
all its members in the NTU embedding exactly when its worth exceeds their total current utility. -/
theorem blocks_toNTUGame_iff (v : CoopGame Player) {S : Finset Player} (hS : S.Nonempty)
    (x : Player → ℝ) : v.toNTUGame.Blocks S x ↔ ∑ i ∈ S, x i < v.charFun (S : Set Player) := by
  rw [NTUGame.blocks_iff_of_nonempty hS]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (Finset.sum_lt_sum_of_nonempty hS hxy).trans_le (mem_feasible_toNTUGame.mp hy)
  · intro h
    let δ := (v.charFun (S : Set Player) - ∑ i ∈ S, x i) / S.card
    have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hδ : 0 < δ := div_pos (sub_pos.mpr h) hcard
    refine ⟨fun i => x i + δ, mem_feasible_toNTUGame.mpr ?_, fun i _ => lt_add_of_pos_right _ hδ⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]
    rw [show δ * (S.card : ℝ) = v.charFun (S : Set Player) - ∑ i ∈ S, x i from
      div_mul_cancel₀ _ hcard.ne']
    exact (add_sub_cancel _ _).le

variable [Fintype Player]

/-- **A nonempty core of the TU embedding gives a TU core allocation.** For a normalized TU game
on a finite player type, if its NTU embedding has a core member, the original game has a core
allocation. An unblocked member's coalition sums bound the worths from above and its total does
not exceed the grand worth, which implies TU balancedness and hence existence by the
Bondareva–Shapley theorem. -/
theorem exists_isCoreAllocation_of_core_nonempty (v : CoopGame Player)
    (h : v.toNTUGame.core.Nonempty) : ∃ x, BondarevaShapleyWanted.IsCoreAllocation v x := by
  classical
  obtain ⟨x, hx⟩ := h
  obtain ⟨hgrand, hblock⟩ := NTUGame.mem_core_iff.mp hx
  have hworth (S : Finset Player) : v.charFun (S : Set Player) ≤ ∑ i ∈ S, x i := by
    by_cases hS : S.Nonempty
    · refine le_of_not_gt fun hlt => ?_
      obtain ⟨y, hy, hxy⟩ := (NTUGame.blocks_iff_of_nonempty hS).mp
        ((v.blocks_toNTUGame_iff hS x).mpr hlt)
      obtain ⟨i, hi, hle⟩ := hblock S hS y hy
      exact (hxy i hi).not_ge hle
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS, v.empty]
  apply (BondarevaShapleyWanted.bondareva_shapley v).mpr
  apply (isBalanced_iff_forall_isBalancedWeights v).mpr
  intro w hw
  calc
    ∑ S : Finset Player, w S * v.charFun (S : Set Player)
        ≤ ∑ S : Finset Player, w S * ∑ i ∈ S, x i :=
      Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hworth S) (hw.nonneg S)
    _ = ∑ S : Finset Player, ∑ i ∈ S, w S * x i := by simp only [Finset.mul_sum]
    _ = ∑ i : Player, ∑ S ∈ univ.filter (i ∈ ·), w S * x i := by
      exact Finset.sum_comm' (fun S i => by simp)
    _ = ∑ i : Player, x i := by simp only [← Finset.sum_mul, hw.coverage, one_mul]
    _ ≤ v.charFun Set.univ := by
      simpa only [Finset.coe_univ] using mem_feasible_toNTUGame.mp hgrand

end ShapleyValue.CoopGame
end MathlibExt.GameTheory
