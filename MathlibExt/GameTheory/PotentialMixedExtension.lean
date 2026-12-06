/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.MixedNashExistence
public import MathlibExt.GameTheory.PotentialTypes
import MathlibExt.GameTheory.MixedNashSupport
import MathlibExt.GameTheory.MixedPayoffComputations

/-!
# Potentials of a finite game and of its mixed extension

In the mixed extension of a finite game, each player `i` chooses a mixed strategy, a point of the
standard simplex `StdSimplex ℝ (A i)` of probability vectors on its finite strategy set `A i`, and
bears the expected cost `expectedPayoff c σ i = ∑ s, (∏ j, (σ j).weights (s j)) * c i s` of
independent mixing according to the mixed profile `σ`. A finite game admits a weighted potential if
and only if its mixed extension does, for the same weights, and likewise for exact potentials. A
potential `Φ` of the game extends multilinearly to the potential
`σ ↦ ∑ s, (∏ j, (σ j).weights (s j)) * Φ s` of the mixed extension, and a potential of the mixed
extension restricts, at the profiles of point masses, to a potential of the game.

For the forward direction, the expected cost of player `i` minus `w i` times the multilinear
extension is the expectation of `c i - w i • Φ`, a function that does not depend on the strategy of
`i`. Its expectation then does not depend on the mixed strategy of `i` either, since the expected
payoff is affine in that strategy (`expectedPayoff_update_eq_sum_update_single`).

## Main results

* `exists_potential_iff_mixedExtension`: a finite game admits a weighted, or exact, potential if
  and only if its mixed extension does, the multilinear extension of a potential of the game being
  one of the mixed extension.

## References

* D. Monderer and L. S. Shapley, *Potential games*, Games and Economic Behavior 14 (1996),
  124–143: Lemma 2.10, p. 131, and (2.4) in its proof, p. 132, for payoffs; `w`-potentials, for
  positive weights, are defined by (2.2), p. 127, and exact potentials on p. 128.
-/

public section

namespace MathlibExt.GameTheory.PotentialGame

open Convexity MathlibExt.GameTheory.MixedNashExistence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

/-- If `f` ignores the strategy of player `i`, its expectation is the same whichever point mass
`i` plays. -/
private theorem expectedPayoff_update_single_eq_of_forall_update_eq (f : (∀ j, A j) → ℝ) (i : ι)
    (hf : ∀ s (a : A i), f (Function.update s i a) = f s) (σ : ∀ j, StdSimplex ℝ (A j)) (k : ι)
    (b b' : A i) :
    expectedPayoff (fun _ => f) (Function.update σ i (StdSimplex.single b)) k =
      expectedPayoff (fun _ => f) (Function.update σ i (StdSimplex.single b')) k := by
  classical
  -- Exchange `b` and `b'` in the strategy of player `i`.
  let e : Equiv.Perm (∀ j, A j) :=
    { toFun := fun s => Function.update s i (Equiv.swap b b' (s i))
      invFun := fun s => Function.update s i (Equiv.swap b b' (s i))
      left_inv := fun s => by simp
      right_inv := fun s => by simp }
  unfold expectedPayoff
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have he : e s = Function.update s i (Equiv.swap b b' (s i)) := rfl
  dsimp only
  rw [he, hf]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, StdSimplex.weights_single, Finsupp.single_apply]
    congr 1
    exact propext ⟨fun h => by rw [← h, Equiv.swap_apply_left],
      fun h => by
        have h' := Equiv.swap_apply_eq_iff.mp h.symm
        rw [Equiv.swap_apply_right] at h'
        exact h'.symm⟩
  · simp only [Function.update_of_ne hj]

/-- If `f` ignores the strategy of player `i`, its expectation does not depend on the mixed
strategy of `i`. -/
private theorem expectedPayoff_update_eq_of_forall_update_eq (f : (∀ j, A j) → ℝ) (i : ι)
    (hf : ∀ s (a : A i), f (Function.update s i a) = f s) (σ : ∀ j, StdSimplex ℝ (A j)) (k : ι)
    (τ : StdSimplex ℝ (A i)) :
    expectedPayoff (fun _ => f) (Function.update σ i τ) k = expectedPayoff (fun _ => f) σ k := by
  rcases isEmpty_or_nonempty (A i) with hA | ⟨⟨b₀⟩⟩
  · exact absurd τ.total_of_fintype (by simp)
  have key (ρ : StdSimplex ℝ (A i)) :
      expectedPayoff (fun _ => f) (Function.update σ i ρ) k =
        expectedPayoff (fun _ => f) (Function.update σ i (StdSimplex.single b₀)) k := by
    rw [expectedPayoff_update_eq_sum_update_single]
    simp_rw [expectedPayoff_update_single_eq_of_forall_update_eq f i hf σ k _ b₀]
    rw [← Finset.sum_mul, ρ.total_of_fintype, one_mul]
  rw [key τ, ← key (σ i), Function.update_eq_self]

/-- The multilinear extension of a weighted potential of a finite game is a weighted potential of
its mixed extension, for the same weights. -/
private theorem isWeightedPotential_expectedPayoff {c : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ} {w : ι → ℝ} (h : IsWeightedPotential c Φ w) :
    IsWeightedPotential (fun i (σ : ∀ j, StdSimplex ℝ (A j)) => expectedPayoff c σ i)
      (fun σ => ∑ s, (∏ j, (σ j).weights (s j)) * Φ s) w := by
  refine ⟨h.1, fun σ i τ => ?_⟩
  have hD : ∀ s (a : A i), c i (Function.update s i a) - w i * Φ (Function.update s i a) =
      c i s - w i * Φ s := by
    intro s a
    linarith [h.2 s i a]
  have key := expectedPayoff_update_eq_of_forall_update_eq
    (fun s => c i s - w i * Φ s) i hD σ i τ
  have lin (ρ : ∀ j, StdSimplex ℝ (A j)) :
      expectedPayoff (fun _ s => c i s - w i * Φ s) ρ i =
        expectedPayoff c ρ i - w i * ∑ s, (∏ j, (ρ j).weights (s j)) * Φ s := by
    unfold expectedPayoff
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [lin, lin] at key
  linarith

/-- A weighted potential of the mixed extension of a finite game restricts, at the profiles of
point masses, to a weighted potential of the game, for the same weights. -/
private theorem isWeightedPotential_of_expectedPayoff {c : ι → (∀ j, A j) → ℝ}
    {Ψ : (∀ j, StdSimplex ℝ (A j)) → ℝ} {w : ι → ℝ}
    (h : IsWeightedPotential (fun i (σ : ∀ j, StdSimplex ℝ (A j)) => expectedPayoff c σ i) Ψ w) :
    IsWeightedPotential c (fun s => Ψ fun j => StdSimplex.single (s j)) w := by
  refine ⟨h.1, fun s i a => ?_⟩
  have hupd : (fun j => StdSimplex.single (R := ℝ) (Function.update s i a j)) =
      Function.update (fun j => StdSimplex.single (s j)) i (StdSimplex.single a) :=
    funext fun j => Function.apply_update (fun j => StdSimplex.single (R := ℝ) (X := A j)) s i a j
  have key := h.2 (fun j => StdSimplex.single (s j)) i (StdSimplex.single a)
  dsimp only at key ⊢
  rw [← hupd, expectedPayoff_single, expectedPayoff_single] at key
  exact key

/-- **Potentials of a finite game and of its mixed extension.** Let `ι` be a finite type of players
with decidable equality, `A i` the finite strategy set of player `i`, `c i s` the real cost of
player `i` at the pure profile `s`, and `w : ι → ℝ` a vector of weights. In the mixed extension, a
mixed profile `σ` gives each player `i` a point `σ i` of the standard simplex `StdSimplex ℝ (A i)`
of probability vectors on `A i`, and player `i` bears the expected cost
`expectedPayoff c σ i = ∑ s, (∏ j, (σ j).weights (s j)) * c i s` of independent mixing; its
unilateral deviations are the changes of one player's mixed strategy. Then:

* `c` admits a weighted potential with weights `w` if and only if the expected costs do;
* if `Φ` is a weighted potential of `c` with weights `w`, its multilinear extension
  `σ ↦ ∑ s, (∏ j, (σ j).weights (s j)) * Φ s` is a weighted potential of the expected costs, with
  weights `w`;
* `c` admits an exact potential if and only if the expected costs do;
* if `Φ` is an exact potential of `c`, its multilinear extension is an exact potential of the
  expected costs.

A weighted potential requires every `w i` to be strictly positive; costs are used, and both
differences are taken as new minus old. No strategy set needs to be nonempty.

Monderer and Shapley work with payoffs, the negated costs here, and with potentials of the payoffs,
the negated potentials here: a finite game is a `w`-potential game, for weights `w` that are
positive numbers, if and only if its mixed extension is one (Lemma 2.10); their exact potentials are
the `w`-potentials with every weight `1` (p. 128), and the multilinear extension of a `w`-potential
appears in the proof of the lemma, as (2.4).

Source: D. Monderer and L. S. Shapley, *Potential games*, Games and Economic Behavior 14 (1996),
124–143, Lemma 2.10, p. 131, and (2.4) in its proof, p. 132.
-/
theorem exists_potential_iff_mixedExtension (c : ι → (∀ i, A i) → ℝ) (w : ι → ℝ) :
    ((∃ Φ : (∀ i, A i) → ℝ, IsWeightedPotential c Φ w) ↔
        ∃ Ψ : (∀ i, StdSimplex ℝ (A i)) → ℝ,
          IsWeightedPotential (fun i (σ : ∀ j, StdSimplex ℝ (A j)) => expectedPayoff c σ i) Ψ w) ∧
      (∀ Φ : (∀ i, A i) → ℝ, IsWeightedPotential c Φ w →
        IsWeightedPotential (fun i (σ : ∀ j, StdSimplex ℝ (A j)) => expectedPayoff c σ i)
          (fun σ => ∑ s, (∏ j, (σ j).weights (s j)) * Φ s) w) ∧
      ((∃ Φ : (∀ i, A i) → ℝ, IsExactPotential c Φ) ↔
        ∃ Ψ : (∀ i, StdSimplex ℝ (A i)) → ℝ,
          IsExactPotential (fun i (σ : ∀ j, StdSimplex ℝ (A j)) => expectedPayoff c σ i) Ψ) ∧
      ∀ Φ : (∀ i, A i) → ℝ, IsExactPotential c Φ →
        IsExactPotential (fun i (σ : ∀ j, StdSimplex ℝ (A j)) => expectedPayoff c σ i)
          (fun σ => ∑ s, (∏ j, (σ j).weights (s j)) * Φ s) := by
  refine ⟨⟨fun ⟨Φ, hΦ⟩ => ⟨_, isWeightedPotential_expectedPayoff hΦ⟩,
      fun ⟨Ψ, hΨ⟩ => ⟨_, isWeightedPotential_of_expectedPayoff hΨ⟩⟩,
    fun Φ hΦ => isWeightedPotential_expectedPayoff hΦ,
    ⟨fun ⟨Φ, hΦ⟩ => ⟨fun σ => ∑ s, (∏ j, (σ j).weights (s j)) * Φ s, ?_⟩,
      fun ⟨Ψ, hΨ⟩ => ⟨fun s => Ψ fun j => StdSimplex.single (s j), ?_⟩⟩, fun Φ hΦ => ?_⟩
  · exact isWeightedPotential_one_iff_isExactPotential.mp
      (isWeightedPotential_expectedPayoff (isWeightedPotential_one_iff_isExactPotential.mpr hΦ))
  · exact isWeightedPotential_one_iff_isExactPotential.mp
      (isWeightedPotential_of_expectedPayoff (isWeightedPotential_one_iff_isExactPotential.mpr hΨ))
  · exact isWeightedPotential_one_iff_isExactPotential.mp
      (isWeightedPotential_expectedPayoff (isWeightedPotential_one_iff_isExactPotential.mpr hΦ))

end MathlibExt.GameTheory.PotentialGame
