/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.BalancedRealizationLP
public import Domains.Biology.Dynamics.ComplexBalanced
import Mathlib.Tactic.Ring

/-!
# From a balanced realization matrix to its mass-action network

The positive off-diagonal entries are precisely the reactions. Matching both the vector
field and the complex fluxes allows the Horn–Jackson equilibrium, Lyapunov and stability
results for edge-indexed networks to apply to realizations given by matrices.

Sources: Szederkényi–Hangos, *Finding complex balanced and detailed balanced realizations of
chemical reaction networks*, §§2.3–2.4 (arXiv:1010.4477); Horn–Jackson, *General mass action
kinetics*, Arch. Rational Mech. Anal. 47 (1972), 81–116.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.BalancedRealizationLP

open Matrix Finset MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S V : Type*}

/-- The directed network of `K`: a positive off-diagonal entry `K i j` represents a
reaction from column `j` of `Y` to column `i` of `Y`.

Sources: Szederkényi–Hangos, §2.2, equations (4)–(7). -/
def reactionNetwork (Y : Matrix S V ℕ) (K : Matrix V V ℝ) :
    ReactionNetwork S {p : V × V // p.1 ≠ p.2 ∧ 0 < K p.1 p.2} where
  src e := Yᵀ e.1.2
  prod e := Yᵀ e.1.1

private theorem flux_pairing [Fintype V] [DecidableEq V] {Y : Matrix S V ℕ} {M : Matrix S V ℝ}
    {K : Matrix V V ℝ} (hK : Realizes Y M K) (g w : V → ℝ) :
    (∑ e : {p : V × V // p.1 ≠ p.2 ∧ 0 < K p.1 p.2},
      (g e.1.1 - g e.1.2) * (K e.1.1 e.1.2 * w e.1.2)) = ∑ i, g i * (K *ᵥ w) i := by
  let edge (p : V × V) := p.1 ≠ p.2 ∧ 0 < K p.1 p.2
  let f (p : V × V) := (g p.1 - g p.2) * (K p.1 p.2 * w p.2)
  have hz : ∑ e : {p // ¬edge p}, f e = 0 := by
    apply sum_eq_zero
    rintro ⟨⟨i, j⟩, hn⟩ _
    by_cases h : i = j
    · simp [f, h]
    · have he : K i j = 0 := le_antisymm (le_of_not_gt (fun hp => hn ⟨h, hp⟩)) (hK.2.2 i j h)
      simp [f, he]
  have hc : (∑ i, ∑ j, g j * (K i j * w j)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    calc
      _ = (∑ i, K i j) * (g j * w j) := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hK.2.1 j, zero_mul]
  calc
    _ = ∑ p, f p := by
      rw [← Fintype.sum_subtype_add_sum_subtype edge f, hz, add_zero]
    _ = _ := by
      simp only [Fintype.sum_prod_type, f, sub_mul, sum_sub_distrib, hc, sub_zero,
        mulVec_apply_eq_sum, mul_sum]

/-- The field of the positive-edge reaction network of a realization is `M ψ(x)` at every
real concentration, with no equilibrium assumption.

Sources: Szederkényi–Hangos, §§2.2–2.3, equations (4)–(5); edge-sum identity derived here. -/
theorem massActionField_eq_mulVec [Fintype S] [Fintype V] [DecidableEq V]
    {Y : Matrix S V ℕ} {M : Matrix S V ℝ} {K : Matrix V V ℝ} (hK : Realizes Y M K) (x : S → ℝ) :
    (reactionNetwork Y K).massActionField (fun e => K e.1.1 e.1.2) x = M *ᵥ activity Y x := by
  funext s
  rw [← hK.1, ← mulVec_mulVec]
  exact (sum_congr rfl fun e _ => mul_comm _ _).trans
    (flux_pairing hK (fun j => (Y s j : ℝ)) (activity Y x))

private theorem flux_at_complex [Fintype S] [Fintype V] [DecidableEq V]
    {Y : Matrix S V ℕ} {M : Matrix S V ℝ} {K : Matrix V V ℝ} (hK : Realizes Y M K)
    (x : S → ℝ) (z : S → ℕ) :
    let N := reactionNetwork Y K
    let k := fun e : {p : V × V // p.1 ≠ p.2 ∧ 0 < K p.1 p.2} => K e.1.1 e.1.2
    (∑ e ∈ univ.filter (fun e => N.prod e = z), N.rate k x e) -
      (∑ e ∈ univ.filter (fun e => N.src e = z), N.rate k x e) =
        ∑ i, if Yᵀ i = z then (K *ᵥ activity Y x) i else 0 := by
  let g (i : V) : ℝ := if Yᵀ i = z then 1 else 0
  dsimp only
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  calc
    _ = _ := (sum_congr rfl fun e _ => show _ = (g e.1.1 - g e.1.2) *
        (K e.1.1 e.1.2 * activity Y x e.1.2) by
      by_cases hi : Yᵀ e.1.1 = z <;> by_cases hj : Yᵀ e.1.2 = z <;>
        simp [g, reactionNetwork, ReactionNetwork.rate, activity,
          ComplexDetailedBalance.monomial_eq_prod, hi, hj])
    _ = _ := flux_pairing hK g (activity Y x)
    _ = _ := sum_congr rfl fun i _ => by simp [g, ite_mul]

/-- At any real `x`, the algebraic equation `K ψ(x) = 0` gives equality of incoming and
outgoing flux sums in the positive-edge network. When the reference concentration satisfies
`x s > 0` for every species, this is complex balance in the chemical sense of Definition 2.1;
the Horn–Jackson results then apply with strictly positive rates on the retained edges.

Sources: Szederkényi–Hangos, §2.4, Definition 2.1; translation to edge sums derived here. -/
theorem network_complexBalanced [Fintype S] [Fintype V] [DecidableEq V]
    {Y : Matrix S V ℕ} {M : Matrix S V ℝ} {K : Matrix V V ℝ} (hK : Realizes Y M K)
    {x : S → ℝ} (h : K *ᵥ activity Y x = 0) :
    (reactionNetwork Y K).IsComplexBalanced (fun e => K e.1.1 e.1.2) x := by
  intro z
  apply Eq.symm
  apply sub_eq_zero.mp
  simpa [h] using flux_at_complex hK x z

/-- If the listed complexes are distinct and the realization is complex balanced at one
positive concentration, every positive equilibrium of `M ψ` also satisfies `K ψ = 0`.

Sources: Szederkényi–Hangos, §2.4, property P5; Horn–Jackson (1972). -/
theorem complexBalanced_at_positive_equilibrium [Fintype S] [Fintype V]
    {Y : Matrix S V ℕ} (hY : Function.Injective Yᵀ) {M : Matrix S V ℝ} {K : Matrix V V ℝ}
    (hK : Realizes Y M K) {a x : S → ℝ} (ha : ∀ s, 0 < a s) (hbal : K *ᵥ activity Y a = 0)
    (hx : ∀ s, 0 < x s) (heq : M *ᵥ activity Y x = 0) : K *ᵥ activity Y x = 0 := by
  classical
  have h := (reactionNetwork Y K).isComplexBalanced_of_massActionField_eq_zero
    (fun e => e.2.2) ha (network_complexBalanced hK hbal) hx
    ((massActionField_eq_mulVec hK x).trans heq)
  funext i
  have hf := flux_at_complex hK x (Yᵀ i)
  dsimp only at hf
  rw [h (Yᵀ i), sub_self] at hf
  simpa [hY.eq_iff] using hf.symm

end Domains.Biology.Dynamics.BalancedRealizationLP
