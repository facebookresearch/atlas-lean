/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RandomReshufflingData
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
import CSLibExt.Algorithms.Lean.Random.ExpectedCost
import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
import CSLibExt.MachineLearning.GeneralizationBounds.SGDStability
import CSLibExt.Probability.PMF
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-!
# Random reshuffling epoch iteration

An epoch reuses the stochastic gradient method along a prescribed finite permutation of the
labels. Reshuffling samples a new order independently before every epoch and retains the orders
and iterates. Smoothness and convexity are not needed to define the iteration.

## References

* Konstantin Mishchenko, Ahmed Khaled and Peter Richtárik,
  *Random Reshuffling: Simple Analysis with Vast Improvements*, Advances in Neural Information
  Processing Systems 33 (2020), equation (1) and §1.1, p. 2, Algorithm 1.
  https://proceedings.neurips.cc/paper_files/paper/2020/file/c8cc6e90ccbff44c9cee23611711cdc4-Paper.pdf
-/

public section

open scoped BigOperators ENNReal

namespace Cslib.MachineLearning

open Cslib.Algorithms.Lean.TimeM (uniformPermutation)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk sgmIterate)
open MathlibExt.Probability.FokkerPlanck (grad pderiv)

variable {n d T : ℕ}

private noncomputable def epochTrace [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ) (γ : ℝ)
    (x : Fin d → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : Fin d → ℝ :=
  WithLp.ofLp (sgmIterate (fun w k => f k (WithLp.ofLp w)) (fun _ => γ) (WithLp.toLp 2 x) id
    (fun j => if h : j < n then π ⟨j, h⟩ else π 0) i.val)

private theorem ofLp_gradient (f : (Fin d → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hf : Differentiable ℝ f) :
    WithLp.ofLp (gradient (fun w : EuclideanSpace ℝ (Fin d) => f (WithLp.ofLp w)) x) =
      grad f (WithLp.ofLp x) := by
  funext j
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have h := inner_gradient_left (𝕜 := ℝ) (f := f ∘ e) (x := x)
    (y := EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h
  simp only [one_mul, RCLike.conj_to_real] at h
  change (gradient (f ∘ e) x).ofLp j = fderiv ℝ f (e x) (Pi.single j 1)
  rw [h, ((hf (e x)).hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt).fderiv]
  rfl

private theorem uniform_map_orders (n : ℕ) :
    (uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ => List.ofFn fun i => σ i) =
      uniformPermutation (List.finRange n) := by
  unfold uniformPermutation
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (List.finRange n).length) :=
    (finCongr List.length_finRange.symm).permCongr
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext σ
  apply List.ext_getElem
  · simp
  · intro i ha hb
    simp only [Function.comp_apply, List.getElem_ofFn, List.get_eq_getElem, List.getElem_finRange]
    apply Fin.ext
    rfl

/- Keep the sampler on permutations by inverting the list representation on its image. -/
private noncomputable def orderLaw (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  (uniformPermutation (List.finRange n)).map (Function.invFun fun σ => List.ofFn fun i => σ i)

private theorem orderLaw_eq_uniform (n : ℕ) :
    orderLaw n = uniformOfFintype (Equiv.Perm (Fin n)) := by
  have hinj : Function.Injective (fun σ : Equiv.Perm (Fin n) => List.ofFn fun i => σ i) := by
    intro σ τ h
    exact Equiv.ext (congrFun (List.ofFn_injective h))
  rw [orderLaw, ← uniform_map_orders, PMF.map_comp, (Function.leftInverse_invFun hinj).id,
    PMF.map_id]

private noncomputable def orderHistory (n : ℕ) : (T : ℕ) → PMF (Fin T → Equiv.Perm (Fin n))
  | 0 => PMF.pure (fun i => Fin.elim0 i)
  | T + 1 => (orderLaw n).bind (fun head => (orderHistory n T).map (Fin.cons head))

private theorem orderHistory_eq_uniform (n T : ℕ) :
    orderHistory n T = uniformOfFintype (Fin T → Equiv.Perm (Fin n)) := by
  induction T with
  | zero =>
    ext π
    rw [orderHistory, PMF.pure_apply, uniformOfFintype_apply, Fintype.card_pi_const]
    simp [Subsingleton.elim π (fun i => Fin.elim0 i)]
  | succ T ih =>
    rw [orderHistory, orderLaw_eq_uniform, ih]
    exact (Cslib.Probability.PMF.uniformOfFintype_fin_succ (Equiv.Perm (Fin n)) T).symm

private noncomputable def epochStarts
    (epoch : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (π : Fin T → Equiv.Perm (Fin n)) (t : Fin (T + 1)) : Fin d → ℝ :=
  Fin.foldl t.val
    (fun x j => epoch x (π (Fin.castLE (Nat.le_of_lt_succ t.isLt) j)) (Fin.last n)) x₀

private theorem epochStarts_succ
    (epoch : (Fin d → ℝ) → Equiv.Perm (Fin n) → Fin (n + 1) → (Fin d → ℝ))
    (x₀ : Fin d → ℝ) (π : Fin T → Equiv.Perm (Fin n)) (t : Fin T) :
    epochStarts epoch x₀ π t.succ =
      epoch (epochStarts epoch x₀ π t.castSucc) (π t) (Fin.last n) := by
  simp only [epochStarts, Fin.val_succ, Fin.foldl_succ_last]
  rfl

/-- **Random reshuffling epoch iteration.** Let `n ≥ 1` and let `f k : ℝ^d → ℝ` be differentiable
for each label `k : Fin n` (label `k.val + 1` in one-based notation). Fix a step size `γ > 0`, an
initial point `x₀` and a number `T` of epochs. The objective is `(1/n) ∑ k, f k`. For a prescribed
start `x` and permutation `π`, the epoch trace starts at `x` and at position `i < n` takes the
step `xⁱ⁺¹ = xⁱ - γ • ∇ f (π i) (xⁱ)`. It includes the start and the final prefix of length `n`.
The returned data carry proofs of the initial value and the coordinate-gradient recurrence.

The run law records the `T` orders, the `T + 1` epoch starts (including `x₀` and the final point),
and all `T` prefix traces. Each final prefix is the next epoch's start. Orders are sampled
independently and uniformly; `randomReshuffling_law_apply` gives the mass of a complete run. This
definition does not prove a conditional-probability formula: the probability `1/n!` for the next
order follows by summing `randomReshuffling_law_apply` over continuations of the given history.
Labels cannot repeat within an epoch but an order can recur
across epochs. When `n = 1` there is just one order and one step per epoch. When `T = 0` the only
state is `x₀` and there are no order draws.

Source: Konstantin Mishchenko, Ahmed Khaled and Peter Richtárik,
*Random Reshuffling: Simple Analysis with Vast Improvements*, NeurIPS 2020,
equation (1) and §1.1, p. 2, Algorithm 1. The iteration only needs differentiability, not the
smoothness assumed for the paper's analysis. -/
noncomputable def randomReshuffling [NeZero n] (f : Fin n → (Fin d → ℝ) → ℝ)
    (hf : ∀ k, Differentiable ℝ (f k)) (γ : ℝ) (_hγ : 0 < γ) (x₀ : Fin d → ℝ) (T : ℕ) :
    {run : RandomReshufflingData n d T // ∀ x π,
      run.epoch x π 0 = x ∧ ∀ i : Fin n,
        run.epoch x π i.succ = run.epoch x π i.castSucc - γ •
          grad (f (π i)) (run.epoch x π i.castSucc)} := by
  let run : RandomReshufflingData n d T := {
    objective := empiricalRisk (fun x k => f k x) id
    epoch := epochTrace f γ
    law := (orderHistory n T).map fun π =>
      let starts := epochStarts (epochTrace f γ) x₀ π
      (π, starts, fun t => epochTrace f γ (starts t.castSucc) (π t)) }
  refine ⟨run, fun x π => ⟨?_, fun i => ?_⟩⟩
  · simp only [run, epochTrace, Fin.val_zero, sgmIterate, WithLp.ofLp_toLp]
  · simp only [run, epochTrace, Fin.val_succ, Fin.val_castSucc, sgmIterate, i.isLt,
      dite_true, Fin.eta, id_eq, WithLp.ofLp_sub, WithLp.ofLp_smul, ofLp_gradient _ _ (hf (π i))]

variable [NeZero n] {f : Fin n → (Fin d → ℝ) → ℝ} {hf : ∀ k, Differentiable ℝ (f k)}
  {γ : ℝ} {hγ : 0 < γ} {x₀ : Fin d → ℝ}

/-- **Objective in a reshuffling run.** At any point `x`, the objective of the run with `n ≥ 1`
components is the average of the component values at `x`. -/
theorem randomReshuffling_objective (x : Fin d → ℝ) :
    (randomReshuffling f hf γ hγ x₀ T).val.objective x = (1 / n : ℝ) * ∑ k, f k x := by
  simp only [randomReshuffling, empiricalRisk, id_eq]

/-- **Empty prefix of a prescribed epoch.** Before the first step, the prefix trace at any order
is the prescribed start, regardless of the run's initial point. -/
theorem randomReshuffling_epoch_zero (x : Fin d → ℝ) (π : Equiv.Perm (Fin n)) :
    (randomReshuffling f hf γ hγ x₀ T).val.epoch x π 0 = x :=
  ((randomReshuffling f hf γ hγ x₀ T).property x π).1

/-- **Component gradient step in a prescribed epoch.** At each `i : Fin n`, the next prefix is
obtained from the current prefix by subtracting `γ` times the gradient of component `π i` at that
current prefix. -/
theorem randomReshuffling_epoch_succ (x : Fin d → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    let epoch := (randomReshuffling f hf γ hγ x₀ T).val.epoch x π
    epoch i.succ = epoch i.castSucc - γ • grad (f (π i)) (epoch i.castSucc) :=
  ((randomReshuffling f hf γ hγ x₀ T).property x π).2 i

/-- **Coordinate form of the step with a known derivative.** If `L` is the Fréchet derivative of
component `π i` at the current prefix, then at coordinate `j` the step subtracts `γ * L eⱼ`, where
`eⱼ` is the coordinate unit vector. -/
theorem randomReshuffling_epoch_succ_apply (x : Fin d → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n)
    (L : (Fin d → ℝ) →L[ℝ] ℝ)
    (hL : HasFDerivAt (f (π i)) L ((randomReshuffling f hf γ hγ x₀ T).val.epoch x π i.castSucc))
    (j : Fin d) :
    (randomReshuffling f hf γ hγ x₀ T).val.epoch x π i.succ j =
      (randomReshuffling f hf γ hγ x₀ T).val.epoch x π i.castSucc j - γ * L (Pi.single j 1) := by
  rw [randomReshuffling_epoch_succ]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, grad, pderiv, hL.fderiv]

open scoped Classical in
/-- **Mass of a prescribed reshuffling outcome.** An order history `π`, sequence of starts `xs`
and family of prefixes `ys` have joint mass `1 / (n!)^T` if `xs 0 = x₀`, every `ys t` is the
prescribed-order trace from `xs t.castSucc` along `π t`, and `xs t.succ = ys t (Fin.last n)` at each
`t : Fin T`. All other outcomes have mass zero. For `T = 0` the consistency checks quantify over
no epochs, and the mass is `1` exactly at the prescribed initial point. -/
theorem randomReshuffling_law_apply (π : Fin T → Equiv.Perm (Fin n))
    (xs : Fin (T + 1) → Fin d → ℝ) (ys : Fin T → Fin (n + 1) → Fin d → ℝ) :
    (randomReshuffling f hf γ hγ x₀ T).val.law (π, xs, ys) =
      if xs 0 = x₀ ∧ ∀ t : Fin T,
        ys t = (randomReshuffling f hf γ hγ x₀ T).val.epoch (xs t.castSucc) (π t) ∧
          xs t.succ = ys t (Fin.last n)
      then (↑(n.factorial ^ T) : ℝ≥0∞)⁻¹ else 0 := by
  let epoch := epochTrace f γ
  let starts := epochStarts epoch x₀ π
  have htrace : (xs, ys) = (starts, fun t => epoch (starts t.castSucc) (π t)) ↔
      xs 0 = x₀ ∧ ∀ t : Fin T,
        ys t = epoch (xs t.castSucc) (π t) ∧ xs t.succ = ys t (Fin.last n) := by
    constructor
    · intro h
      have hx : xs = starts := congrArg Prod.fst h
      have hy : ys = fun t => epoch (starts t.castSucc) (π t) := congrArg Prod.snd h
      rw [hx, hy]
      exact ⟨rfl, fun t => ⟨rfl, epochStarts_succ epoch x₀ π t⟩⟩
    · rintro ⟨h₀, h⟩
      have hx : xs = starts := by
        funext t
        induction t using Fin.induction with
        | zero => exact h₀
        | succ t ih =>
          rw [(h t).2, (h t).1, ih]
          exact (epochStarts_succ epoch x₀ π t).symm
      have hy : ys = fun t => epoch (starts t.castSucc) (π t) := by
        funext t
        rw [(h t).1, hx]
      exact Prod.ext hx hy
  have hsingle : (π, xs, ys) = (π, starts, fun t => epoch (starts t.castSucc) (π t)) ↔
      xs 0 = x₀ ∧ ∀ t : Fin T,
        ys t = epoch (xs t.castSucc) (π t) ∧ xs t.succ = ys t (Fin.last n) :=
    ⟨fun h => htrace.mp (congrArg Prod.snd h), fun h => congrArg (Prod.mk π) (htrace.mpr h)⟩
  unfold randomReshuffling
  rw [orderHistory_eq_uniform, PMF.map_apply, tsum_eq_single π]
  · rw [hsingle, uniformOfFintype_apply, Fintype.card_pi_const, Fintype.card_perm, Fintype.card_fin]
    split_ifs <;> rfl
  · intro σ hσ
    simp [Ne.symm hσ]

end Cslib.MachineLearning
