/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.MPC.FiniteHorizon
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-!
# Nominal model predictive control: value decrease and stability

For a positive horizon and exact feasible minimizers of a positive-definite quadratic stage cost
with a nonnegative terminal cost, `ControlTheory.MPC.nominal_value_and_stability` gives value
decrease, quadratic bounds, recursive feasibility, convergence, and a stability radius. The
constraints contain the origin, and the admissible terminal feedback fixes zero, keeps the terminal
set inside itself, and satisfies terminal cost decrease. These conditions, with the stated cost
assumptions, force the dynamics to fix the origin at zero input.
The terminal set is contained in the state constraint set and contains an open ball about zero
on which the terminal cost has a nonnegative quadratic upper bound.

## References

* James B. Rawlings, David Q. Mayne and Moritz M. Diehl, *Model Predictive Control: Theory,
  Computation, and Design*, 2nd ed., Nob Hill Publishing, 2017, §2.4, Assumption 2.14,
  Proposition 2.18, the descent calculation, and Theorem 2.19 (pp. 114–120). This is the
  roadmap's quadratic specialization with an explicit radius and no continuity assumptions.
  <https://sites.engineering.ucsb.edu/~jbraw/mpc/MPC-book-2nd-edition-1st-printing.pdf>
* `MathlibExt.ControlTheory.MPC.FiniteHorizon` supplies the finite-horizon model and the
  shift-and-append trajectory and feasibility lemmas used in the descent calculation.
-/

open Filter Matrix Set
open scoped BigOperators Topology

@[expose] public section

namespace ControlTheory.MPC

private theorem spectral_lower_bound {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {α : ℝ} (hα : ∀ i, α ≤ hQ.eigenvalues i)
    (x : EuclideanSpace ℝ (Fin n)) : α * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  let e := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hQ.eigenvectorUnitary
  have hdiag : (diagonal fun i => hQ.eigenvalues i - α).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hα i))
  have he : Q - α • 1 = e (diagonal fun i => hQ.eigenvalues i - α) := by
    rw [← diagonal_sub hQ.eigenvalues (fun _ => α), map_sub, ← smul_one_eq_diagonal,
      map_smul, map_one]
    have hspec : Q = e (diagonal hQ.eigenvalues) := by simpa [e] using hQ.spectral_theorem
    rw [← hspec]
  have hpos : (Q - α • 1).PosSemidef := by
    rw [he]
    simpa only [e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose] using
      hdiag.mul_mul_conjTranspose_same (hQ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have h := hpos.dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa only [dotProduct, pow_two] using h

private theorem shift_cost {X U : Type*} (f : X → U → X) (ℓ : X → U → ℝ) (Vf : X → ℝ)
    (κ : X → U) (x : X) {N : ℕ} (hN : 0 < N) (u : Fin N → U) :
    let y := traj f x u N le_rfl
    Cost f ℓ Vf (f x (u ⟨0, hN⟩)) N (shiftAppend f x u κ) =
      Cost f ℓ Vf x N u - ℓ x (u ⟨0, hN⟩) + (ℓ y (κ y) + Vf (f y (κ y)) - Vf y) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  dsimp only
  let z := f x (u ⟨0, hN⟩)
  let w := shiftAppend f x u κ
  let a (i : Fin (n + 1)) := ℓ (traj f z w i i.isLt.le) (w i)
  let b (i : Fin (n + 1)) := ℓ (traj f x u i i.isLt.le) (u i)
  have hmid (i : Fin n) : a i.castSucc = b i.succ := by
    dsimp [a, b]
    rw [traj_shiftAppend f x hN u κ (i : ℕ) (by omega)]
    simp [w, shiftAppend, i.isLt]
    rfl
  have hlast : a (Fin.last n) = ℓ (traj f x u (n + 1) le_rfl) (κ (traj f x u (n + 1) le_rfl)) := by
    dsimp [a]
    rw [traj_shiftAppend f x hN u κ n le_rfl]
    simp [w, shiftAppend]
  have hend : traj f z w (n + 1) le_rfl =
      f (traj f x u (n + 1) le_rfl) (κ (traj f x u (n + 1) le_rfl)) := by
    rw [traj, traj_shiftAppend f x hN u κ n le_rfl]
    simp [w, shiftAppend]
  change (∑ i, a i) + Vf (traj f z w (n + 1) le_rfl) =
    (∑ i, b i) + Vf (traj f x u (n + 1) le_rfl) - ℓ x (u ⟨0, hN⟩) + _
  rw [Fin.sum_univ_castSucc a, Fin.sum_univ_succ b, hend, hlast]
  simp only [hmid]
  change _ = ℓ x (u ⟨0, hN⟩) + _ + _ - ℓ x (u ⟨0, hN⟩) + _
  abel

private theorem terminal_plan {X U : Type*} {f : X → U → X} {ℓ : X → U → ℝ} {Vf : X → ℝ}
    {Xs Xf : Set X} {Us : Set U} {κ : X → U} (hsub : Xf ⊆ Xs) (hκU : ∀ x ∈ Xf, κ x ∈ Us)
    (hκf : ∀ x ∈ Xf, f x (κ x) ∈ Xf) (hterm : ∀ x ∈ Xf, Vf (f x (κ x)) - Vf x ≤ -ℓ x (κ x))
    {x : X} (hx : x ∈ Xf) (N : ℕ) :
    ∃ u, Feasible f x Us Xs Xf N u ∧ Cost f ℓ Vf x N u ≤ Vf x := by
  let g y := f y (κ y)
  let y k := (g^[k]) x
  have hy : ∀ k, y k ∈ Xf := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [show y (k + 1) = g (y k) from Function.iterate_succ_apply' g k x]
      exact hκf _ ih
  let u (i : Fin N) := κ (y i)
  have ht (k : ℕ) (hk : k ≤ N) : traj f x u k hk = y k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [traj, ih, show y (k + 1) = g (y k) from Function.iterate_succ_apply' g k x]
  refine ⟨u, ⟨fun i => hκU _ (hy i), fun k hk => hsub (ht k hk.le ▸ hy k), ?_⟩, ?_⟩
  · rw [ht]
    exact hy N
  · have hs (M : ℕ) : (∑ i : Fin M, ℓ (y i) (κ (y i))) + Vf (y M) ≤ Vf x := by
      induction M with
      | zero => simp [y]
      | succ M ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h := hterm (y M) (hy M)
        change Vf (g (y M)) - Vf (y M) ≤ -ℓ (y M) (κ (y M)) at h
        rw [← show y (M + 1) = g (y M) from Function.iterate_succ_apply' g M x] at h
        linarith
    simpa only [Cost, ht, u] using hs N

/-- **Nominal MPC value decrease, recursive feasibility and stability.** Let `f` be real
Euclidean state/input dynamics with horizon `N > 0`. The state, input and terminal sets `Xs`, `Us`
and `Xf` contain zero, and `Xf ⊆ Xs`. The stage cost `ℓ` is $x^T Q x + u^T R u$
for positive-definite matrices `Q` and `R`; `α` is the smallest eigenvalue of `Q` (so the state
dimension is positive and `α > 0`). The terminal cost `Vf` is nonnegative on `Xf` with `Vf 0 = 0`.
On `Xf`, the terminal feedback `κ` is admissible, fixes zero, takes successors into `Xf`, and
satisfies `Vf (f x (κ x)) - Vf x ≤ -ℓ x (κ x)`. The open ball `‖x‖ < r` for `r > 0` lies in
`Xf`, with `Vf x ≤ β * ‖x‖ ^ 2` there and `β ≥ 0`.

The equilibrium `f 0 0 = 0` follows from these assumptions. Invariance and `κ 0 = 0` put
`y = f 0 0` in `Xf`. Since `ℓ 0 0 = 0` and `Vf 0 = 0`, descent at zero gives `Vf y ≤ 0`,
so `Vf y = 0` by nonnegativity on `Xf`. Invariance puts the terminal successor of `y` in `Xf`
as well. Its nonnegative terminal cost and descent at `y` give `ℓ y (κ y) ≤ 0`. The quadratic
lower bound `α * ‖y‖ ^ 2 ≤ ℓ y (κ y)` and `0 < α` then force `y = 0`.

`XN` consists of states admitting a `Feasible` plan. At each such state `opt` picks a feasible
minimizer of `Cost`, so its cost `V` is the attained infimum. The one-step closed loop `next`
applies the first input of that plan. Then:

1. `next` preserves `XN`, and `V (next x) ≤ V x - ℓ x (opt x ⟨0, hN⟩)` on `XN`.
2. `α * ‖x‖ ^ 2 ≤ V x` on `XN`; on `‖x‖ < r`, `x ∈ XN` and
   `V x ≤ Vf x ≤ β * ‖x‖ ^ 2`.
3. All iterates from `XN` stay in `XN` and converge to zero.
4. For every `ε > 0`, `δ = min r (ε * √(α / β))` if `β ≠ 0`, or `δ = r` if `β = 0`, is
   positive. All iterates from feasible states initially of norm `< δ` have norm `< ε`.

`Vf` and `κ` are expressed as total extensions of their values on `Xf`; `opt` is unrestricted
outside `XN`. No continuity or uniqueness of minimizers is required. This is the roadmap's
quadratic specialization of Rawlings, Mayne and Diehl, *Model Predictive Control: Theory,
Computation, and Design*, 2nd ed. (2017), §2.4, Assumption 2.14, Proposition 2.18 and
Theorem 2.19 (pp. 114–120), with the explicit stability radius. -/
theorem nominal_value_and_stability {n m N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Xs Xf : Set (EuclideanSpace ℝ (Fin n))} {Us : Set (EuclideanSpace ℝ (Fin m))}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Vf : EuclideanSpace ℝ (Fin n) → ℝ} {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {r β α : ℝ} (hN : 0 < N) (_hXs₀ : 0 ∈ Xs) (_hUs₀ : 0 ∈ Us)
    (_hXf₀ : 0 ∈ Xf) (hsub : Xf ⊆ Xs) (hQ : Q.PosDef) (hR : R.PosDef)
    (hα : IsLeast (range hQ.isHermitian.eigenvalues) α) (hVf : ∀ x ∈ Xf, 0 ≤ Vf x)
    (_hVf₀ : Vf 0 = 0) (_hκ₀ : κ 0 = 0) (hκU : ∀ x ∈ Xf, κ x ∈ Us)
    (hκf : ∀ x ∈ Xf, f x (κ x) ∈ Xf) (hr : 0 < r) (hβ : 0 ≤ β)
    (hlocal : ∀ x, ‖x‖ < r → x ∈ Xf ∧ Vf x ≤ β * ‖x‖ ^ 2)
    (opt : EuclideanSpace ℝ (Fin n) → Fin N → EuclideanSpace ℝ (Fin m)) :
    let ℓ := fun (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) =>
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)
    let XN := {x | ∃ u, Feasible f x Us Xs Xf N u}
    let V := fun x => Cost f ℓ Vf x N (opt x)
    let next := fun x => f x (opt x ⟨0, hN⟩)
    (∀ x ∈ Xf, Vf (f x (κ x)) - Vf x ≤ -ℓ x (κ x)) →
    (∀ x ∈ XN, Feasible f x Us Xs Xf N (opt x) ∧
      IsMinOn (Cost f ℓ Vf x N) {u | Feasible f x Us Xs Xf N u} (opt x)) →
    (∀ x ∈ XN, next x ∈ XN ∧ V (next x) ≤ V x - ℓ x (opt x ⟨0, hN⟩)) ∧
    ((∀ x ∈ XN, α * ‖x‖ ^ 2 ≤ V x) ∧
      ∀ x, ‖x‖ < r → x ∈ XN ∧ V x ≤ Vf x ∧ Vf x ≤ β * ‖x‖ ^ 2) ∧
    (∀ x₀ ∈ XN, (∀ k, (next^[k]) x₀ ∈ XN) ∧
      Tendsto (fun k => (next^[k]) x₀) atTop (𝓝 0)) ∧
    (∀ ε > 0, let δ := if β = 0 then r else min r (ε * Real.sqrt (α / β))
      0 < δ ∧ ∀ x₀ ∈ XN, ‖x₀‖ < δ → ∀ k, ‖(next^[k]) x₀‖ < ε) := by
  intro ℓ XN V next hterm hopt
  have hαpos : 0 < α := by
    obtain ⟨i, rfl⟩ := hα.1
    exact hQ.eigenvalues_pos i
  have hstage x u : α * ‖x‖ ^ 2 ≤ ℓ x u := by
    have hx := spectral_lower_bound hQ.isHermitian (fun i => hα.2 (mem_range_self i)) x
    have hu := hR.posSemidef.dotProduct_mulVec_nonneg u.ofLp
    rw [star_trivial] at hu
    exact hx.trans (le_add_of_nonneg_right hu)
  have hnonneg x u : 0 ≤ ℓ x u :=
    (mul_nonneg hαpos.le (sq_nonneg ‖x‖)).trans (hstage x u)
  have hstep x (hx : x ∈ XN) : next x ∈ XN ∧ V (next x) ≤ V x - ℓ x (opt x ⟨0, hN⟩) := by
    have hu := (hopt x hx).1
    let w := shiftAppend f x (opt x) κ
    have hw : Feasible f (next x) Us Xs Xf N w :=
      feasible_shift f x Us Xs Xf hN hsub κ hκU hκf (opt x) hu
    have hnext : next x ∈ XN := ⟨w, hw⟩
    refine ⟨hnext, (isMinOn_iff.mp (hopt (next x) hnext).2 w hw).trans ?_⟩
    rw [shift_cost f ℓ Vf κ x hN (opt x)]
    have h := hterm _ hu.2.2
    change _ ≤ Cost f ℓ Vf x N (opt x) - ℓ x (opt x ⟨0, hN⟩)
    linarith
  have hlo x (hx : x ∈ XN) : α * ‖x‖ ^ 2 ≤ V x := by
    have hVₙ := hVf _ (hopt x hx).1.2.2
    let a (i : Fin N) := ℓ (traj f x (opt x) i i.isLt.le) (opt x i)
    have hsum : a ⟨0, hN⟩ ≤ ∑ i, a i :=
      Finset.single_le_sum (f := a) (fun i _ => hnonneg _ _) (Finset.mem_univ _)
    exact (hstage x _).trans (hsum.trans (le_add_of_nonneg_right hVₙ))
  have hup x (hx : ‖x‖ < r) : x ∈ XN ∧ V x ≤ Vf x ∧ Vf x ≤ β * ‖x‖ ^ 2 := by
    obtain ⟨hxf, hvf⟩ := hlocal x hx
    obtain ⟨u, hu, hc⟩ := terminal_plan hsub hκU hκf hterm hxf N
    have hxn : x ∈ XN := ⟨u, hu⟩
    exact ⟨hxn, (isMinOn_iff.mp (hopt x hxn).2 u hu).trans hc, hvf⟩
  have hmem x (hx : x ∈ XN) : ∀ k, (next^[k]) x ∈ XN := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact (hstep _ ih).1
  have hdrop x (hx : x ∈ XN) k :
      α * ‖(next^[k]) x‖ ^ 2 ≤ V ((next^[k]) x) - V ((next^[k + 1]) x) := by
    rw [Function.iterate_succ_apply']
    exact (hstage _ _).trans (le_sub_comm.mp (hstep _ (hmem x hx k)).2)
  have hmono x (hx : x ∈ XN) : Antitone (fun k => V ((next^[k]) x)) := by
    apply antitone_nat_of_succ_le
    intro k
    exact sub_nonneg.mp ((mul_nonneg hαpos.le (sq_nonneg _)).trans (hdrop x hx k))
  refine ⟨hstep, ⟨hlo, hup⟩, ?_, ?_⟩
  · intro x hx
    refine ⟨hmem x hx, ?_⟩
    let v k := V ((next^[k]) x)
    have hbdd : BddBelow (range v) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact (mul_nonneg hαpos.le (sq_nonneg _)).trans (hlo _ (hmem x hx k))
    have hlim : Tendsto v atTop (𝓝 (⨅ k, v k)) := tendsto_atTop_ciInf (hmono x hx) hbdd
    have hsucc : Tendsto (fun k => v (k + 1)) atTop (𝓝 (⨅ k, v k)) :=
      hlim.comp (tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id)
    have hdiff : Tendsto (fun k => v k - v (k + 1)) atTop (𝓝 0) := by
      simpa only [sub_self] using hlim.sub hsucc
    have hsq : Tendsto (fun k => ‖(next^[k]) x‖ ^ 2) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) (by
        simpa only [zero_div] using hdiff.div_const α)
      exact (le_div_iff₀ hαpos).2 (by simpa only [mul_comm] using hdrop x hx k)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    rw [← Real.sqrt_zero]
    refine ((Real.continuous_sqrt.tendsto 0).comp hsq).congr (fun k => ?_)
    change Real.sqrt (‖(next^[k]) x‖ ^ 2) = ‖(next^[k]) x - 0‖
    rw [Real.sqrt_sq (norm_nonneg _), sub_zero]
  · intro ε hε
    dsimp only
    by_cases hb : β = 0
    · rw [ite_eq_left hb]
      refine ⟨hr, fun x hx hxr k => ?_⟩
      have h := (hlo _ (hmem x hx k)).trans ((hmono x hx (Nat.zero_le k)).trans
        ((hup x hxr).2.1.trans (hup x hxr).2.2))
      rw [hb, zero_mul] at h
      have hz : ‖(next^[k]) x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hαpos
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hz.trans_lt (sq_pos_of_pos hε))
    · rw [ite_eq_right hb]
      have hβpos := lt_of_le_of_ne hβ (Ne.symm hb)
      have hs := div_pos hαpos hβpos
      have hεs := mul_pos hε (Real.sqrt_pos.2 hs)
      refine ⟨lt_min hr hεs, fun x hx hxd k => ?_⟩
      have hxr := hxd.trans_le (min_le_left _ _)
      have hxs := hxd.trans_le (min_le_right _ _)
      have h := (hlo _ (hmem x hx k)).trans ((hmono x hx (Nat.zero_le k)).trans
        ((hup x hxr).2.1.trans (hup x hxr).2.2))
      have hstrict : β * ‖x‖ ^ 2 < α * ε ^ 2 := calc
        β * ‖x‖ ^ 2 < β * (ε * Real.sqrt (α / β)) ^ 2 :=
          mul_lt_mul_of_pos_left ((sq_lt_sq₀ (norm_nonneg _) hεs.le).2 hxs) hβpos
        _ = α * ε ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.le, ← mul_assoc, mul_comm β,
                               mul_assoc, mul_div_cancel₀ _ hb, mul_comm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
        (lt_of_mul_lt_mul_left (h.trans_lt hstrict) hαpos.le)

end ControlTheory.MPC
