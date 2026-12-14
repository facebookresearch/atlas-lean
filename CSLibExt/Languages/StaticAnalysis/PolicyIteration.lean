/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Fintype.Defs

/-!
# Min-policy systems and downward policy iteration

Policy iteration computes fixed points of monotone maps on products `∀ i, D i` of complete
linear orders, such as vectors of interval or template bounds in `EReal`, when each coordinate
of the map is the minimum of finitely many monotone local maps (Costan, Gaubert, Goubault,
Martel and Putot, CAV 2005, Sections 3 and 4.2).

* `IsMinPolicyRepresentation F G`: coordinate `i` of `F x` is the minimum over the finite
  nonempty set `P i` of local choices `p` of `G i p x`;
* `policyHom G π`: the monotone map `F_π` of a policy `π`, which chooses `π i` at coordinate `i`;
* `exists_policyHom_eq`: at every point some single policy attains the minimum in all coordinates;
* `IsDownwardMinPolicyIteration`: the sequence of policies and least fixed points produced by
  downward min-policy iteration, with policy evaluation, termination test and greedy policy
  improvement that keeps the current choice wherever the iterate is already a fixed point;
* `exists_isDownwardMinPolicyIteration`: such a sequence exists from every initial policy.

The source also assumes that the least fixed point of each `F_π` is computable; computability is
not modelled here, and policy evaluation is `OrderHom.lfp`.

## References

- A. Costan, S. Gaubert, E. Goubault, M. Martel and S. Putot, *A policy iteration algorithm for
  computing fixed points in static analysis of programs*, CAV 2005, LNCS 3576, Springer, 2005,
  pp. 462–475, Sections 3 and 4.2, doi:10.1007/11513988_46.
-/

@[expose] public section

namespace Cslib.StaticAnalysis

variable {ι : Type*} {D : ι → Type*} [∀ i, CompleteLinearOrder (D i)] {P : ι → Type*}

/-- **Policy map.** For local monotone maps `G i p : (∀ j, D j) →o D i`, one for each coordinate
`i` and local choice `p : P i`, and a policy `π` choosing `π i : P i` at every coordinate, the
monotone map `F_π` with `(F_π x) i = G i (π i) x`.

Source: A. Costan, S. Gaubert, E. Goubault, M. Martel and S. Putot, *A policy iteration
algorithm for computing fixed points in static analysis of programs*, CAV 2005, LNCS 3576,
Springer, 2005, Section 4.2 (policies) and Section 3.2 (Algorithm PI),
doi:10.1007/11513988_46. -/
def policyHom (G : ∀ i, P i → (∀ j, D j) →o D i) (π : ∀ i, P i) : (∀ j, D j) →o ∀ i, D i :=
  OrderHom.pi fun i => G i (π i)

/-- **Coordinate-separable finite min-policy representation.** The local monotone maps
`G i p : (∀ j, D j) →o D i`, with `p` ranging over the local choices `P i` at coordinate `i`,
represent `F` when every set `P i` is finite and nonempty and `(F x) i = ⨅ p, G i p x` for every
point `x` and coordinate `i`. This infimum is then the minimum `min_{p ∈ P i} G i p x`, so `F`
is monotone and `F x = min_π F_π x` over the policies `π`, with `F_π = policyHom G π`.

Source: A. Costan, S. Gaubert, E. Goubault, M. Martel and S. Putot, *A policy iteration
algorithm for computing fixed points in static analysis of programs*, CAV 2005, LNCS 3576,
Springer, 2005, Section 3.1 (`f = inf G`) and Section 4.2 (Proposition 1),
doi:10.1007/11513988_46. -/
def IsMinPolicyRepresentation (F : (∀ j, D j) → ∀ i, D i) (G : ∀ i, P i → (∀ j, D j) →o D i) :
    Prop :=
  (∀ i, Finite (P i)) ∧ (∀ i, Nonempty (P i)) ∧ ∀ x i, F x i = ⨅ p, G i p x

/-- **A single policy attains the minimum.** If the local maps `G` represent `F`, then at every
point `x` some policy `π` satisfies `F_π x = F x`, since coordinate `i` of `F_π x` depends only
on `π i`.

Source: A. Costan, S. Gaubert, E. Goubault, M. Martel and S. Putot, *A policy iteration
algorithm for computing fixed points in static analysis of programs*, CAV 2005, LNCS 3576,
Springer, 2005, Definition 1 (lower selection) and Proposition 1,
doi:10.1007/11513988_46. -/
theorem exists_policyHom_eq {F : (∀ j, D j) → ∀ i, D i} {G : ∀ i, P i → (∀ j, D j) →o D i}
    (hF : IsMinPolicyRepresentation F G) (x : ∀ j, D j) :
    ∃ π : ∀ i, P i, policyHom G π x = F x := by
  obtain ⟨hfin, hne, hF⟩ := hF
  have h : ∀ i, ∃ p, G i p x = ⨅ q, G i q x := fun i => exists_eq_ciInf_of_finite
  choose π hπ using h
  exact ⟨π, funext fun i => (hπ i).trans (hF x i).symm⟩

/-- **Downward min-policy iteration.** The policies `π k` and points `x k` are produced by
downward min-policy iteration for the local maps `G`: for every `k`,

1. *policy evaluation:* `x k` is the least fixed point of `F_{π k} = policyHom G (π k)`;
2. *termination:* if `F (x k) = x k`, the iteration has stopped, and `π (k + 1) = π k`;
3. *policy improvement:* otherwise `π (k + 1)` attains `F` at `x k` in every coordinate,
   `G i (π (k + 1) i) (x k) = F (x k) i`, and keeps the current choice, `π (k + 1) i = π k i`, at
   every coordinate `i` where `F (x k) i = x k i`.

The tie-breaking rule in 3 is the page's; Costan et al. require only `F_{π (k + 1)} (x k) =
F (x k)`.

Source: A. Costan, S. Gaubert, E. Goubault, M. Martel and S. Putot, *A policy iteration
algorithm for computing fixed points in static analysis of programs*, CAV 2005, LNCS 3576,
Springer, 2005, Section 3.2 (Algorithm PI, with the smallest fixed points of Theorem 2),
doi:10.1007/11513988_46. -/
def IsDownwardMinPolicyIteration (F : (∀ j, D j) → ∀ i, D i)
    (G : ∀ i, P i → (∀ j, D j) →o D i) (π : ℕ → ∀ i, P i) (x : ℕ → ∀ i, D i) : Prop :=
  ∀ k, x k = OrderHom.lfp (policyHom G (π k)) ∧
    (F (x k) = x k → π (k + 1) = π k) ∧
    (F (x k) ≠ x k →
      (∀ i, G i (π (k + 1) i) (x k) = F (x k) i) ∧ ∀ i, F (x k) i = x k i → π (k + 1) i = π k i)

/-- **Downward min-policy iteration is well defined.** If the local maps `G` represent `F`, then
from every initial policy `π₀` there is a sequence of policies and points produced by downward
min-policy iteration.

Source: A. Costan, S. Gaubert, E. Goubault, M. Martel and S. Putot, *A policy iteration
algorithm for computing fixed points in static analysis of programs*, CAV 2005, LNCS 3576,
Springer, 2005, Section 3.2 (Algorithm PI), doi:10.1007/11513988_46; the existence proof is
derived here. -/
theorem exists_isDownwardMinPolicyIteration {F : (∀ j, D j) → ∀ i, D i}
    {G : ∀ i, P i → (∀ j, D j) →o D i} (hF : IsMinPolicyRepresentation F G) (π₀ : ∀ i, P i) :
    ∃ (π : ℕ → ∀ i, P i) (x : ℕ → ∀ i, D i), π 0 = π₀ ∧ IsDownwardMinPolicyIteration F G π x := by
  classical
  obtain ⟨hfin, hne, hF⟩ := hF
  have h : ∀ (y : ∀ j, D j) i, ∃ p, G i p y = ⨅ q, G i q y := fun _ _ => exists_eq_ciInf_of_finite
  choose a ha using h
  let step : (∀ i, P i) → ∀ i, P i := fun σ i =>
    if F (OrderHom.lfp (policyHom G σ)) i = OrderHom.lfp (policyHom G σ) i then σ i
    else a (OrderHom.lfp (policyHom G σ)) i
  let π : ℕ → ∀ i, P i := fun k => step^[k] π₀
  refine ⟨π, fun k => OrderHom.lfp (policyHom G (π k)), rfl, fun k => ⟨rfl, ?_, ?_⟩⟩
  all_goals have hsucc : π (k + 1) = step (π k) := Function.iterate_succ_apply' step k π₀
  · intro hfix
    rw [hsucc]
    funext i
    simp [step, hfix]
  · intro _
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rw [hsucc]
      simp only [step]
      split_ifs with hi
      · have hfx := OrderHom.map_lfp (policyHom G (π k))
        have := congrFun hfx i
        exact this.trans hi.symm
      · exact (ha _ i).trans (hF _ i).symm
    · rw [hsucc]
      simp [step, hi]

end Cslib.StaticAnalysis
