/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem

/-!
# Safety under discrete-time disturbances

At a state `x`, the controller chooses an allowed input before the current
disturbance is known. The same input must work for every disturbance at that
step. All carrier types are arbitrary. A controller that wins using past
disturbances can be replaced by one positional controller, with choices that
work simultaneously from every state in the safety kernel.
-/

public section

namespace ControlTheory

variable {X U W : Type*}

/-- A safe invariant set for moves in controller-then-disturbance order. -/
@[expose] def RobustInvariant (S : Cslib.FLTS X (U × W)) (safe : X → Prop)
    (allowed : X → U → Prop) (K : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ K → safe x ∧ ∃ u, allowed x u ∧ ∀ w, S.tr x (u, w) ∈ K

/-- The union of all safe robust invariant sets. -/
def robustSafetyKernel (S : Cslib.FLTS X (U × W)) (safe : X → Prop)
    (allowed : X → U → Prop) : Set X :=
  {x | ∃ K : Set X, x ∈ K ∧ RobustInvariant S safe allowed K}

/-- The safety kernel contains every robust invariant set. -/
theorem subset_robustSafetyKernel {S : Cslib.FLTS X (U × W)} {safe : X → Prop}
    {allowed : X → U → Prop} {K : Set X} (hK : RobustInvariant S safe allowed K) :
    K ⊆ robustSafetyKernel S safe allowed :=
  fun _ hx ↦ ⟨K, hx, hK⟩

/-- The union defining the kernel remains robust invariant. -/
theorem robustSafetyKernel_invariant (S : Cslib.FLTS X (U × W)) (safe : X → Prop)
    (allowed : X → U → Prop) :
    RobustInvariant S safe allowed (robustSafetyKernel S safe allowed) := by
  intro x hx
  obtain ⟨K, hx, hK⟩ := hx
  obtain ⟨hs, u, hu, hw⟩ := hK hx
  exact ⟨hs, u, hu, fun w ↦ subset_robustSafetyKernel hK (hw w)⟩

/-- The kernel is a fixed point of the guarded robust predecessor. -/
theorem mem_robustSafetyKernel_iff (S : Cslib.FLTS X (U × W)) (safe : X → Prop)
    (allowed : X → U → Prop) (x : X) :
    x ∈ robustSafetyKernel S safe allowed ↔
      safe x ∧ ∃ u, allowed x u ∧ ∀ w, S.tr x (u, w) ∈ robustSafetyKernel S safe allowed := by
  refine ⟨fun h ↦ robustSafetyKernel_invariant S safe allowed h, ?_⟩
  intro hx
  let K : Set X := {y | y = x ∨ y ∈ robustSafetyKernel S safe allowed}
  refine ⟨K, Or.inl rfl, ?_⟩
  intro y hy
  change y = x ∨ y ∈ robustSafetyKernel S safe allowed at hy
  have h : safe y ∧ ∃ u, allowed y u ∧ ∀ w, S.tr y (u, w) ∈ robustSafetyKernel S safe allowed := by
    rcases hy with rfl | hy
    · exact hx
    · exact robustSafetyKernel_invariant S safe allowed hy
  obtain ⟨hs, u, hu, hw⟩ := h
  exact ⟨hs, u, hu, fun w ↦ Or.inr (hw w)⟩

/-- One positional policy preserves the entire kernel. The fallback is only
used outside it. -/
theorem exists_robustSafetyFeedback (S : Cslib.FLTS X (U × W)) (safe : X → Prop)
    (allowed : X → U → Prop) (fallback : U) :
    ∃ feedback : X → U, ∀ x ∈ robustSafetyKernel S safe allowed,
      allowed x (feedback x) ∧ ∀ w, S.tr x (feedback x, w) ∈ robustSafetyKernel S safe allowed := by
  classical
  let feedback (x : X) : U :=
    if hx : x ∈ robustSafetyKernel S safe allowed then
      Classical.choose (robustSafetyKernel_invariant S safe allowed hx).2
    else fallback
  refine ⟨feedback, ?_⟩
  intro x hx
  simpa only [feedback, dite_eq_left hx] using
    Classical.choose_spec (robustSafetyKernel_invariant S safe allowed hx).2

/-- A policy at step `n` sees exactly the first `n` disturbances, not the
current disturbance. The initial state is fixed when choosing the policy. -/
def disturbanceHistoryRun (S : Cslib.FLTS X (U × W)) (x₀ : X)
    (policy : (n : ℕ) → (Fin n → W) → U) (d : ℕ → W) : ℕ → X :=
  trajectory S x₀ (fun n ↦ (policy n (fun i ↦ d i), d n))

@[simp] theorem disturbanceHistoryRun_zero (S : Cslib.FLTS X (U × W)) (x₀ : X)
    (policy : (n : ℕ) → (Fin n → W) → U) (d : ℕ → W) :
    disturbanceHistoryRun S x₀ policy d 0 = x₀ := by
  simp [disturbanceHistoryRun]

/-- The history prefix chooses the input, and the current disturbance then
selects the successor. -/
theorem disturbanceHistoryRun_succ (S : Cslib.FLTS X (U × W)) (x₀ : X)
    (policy : (n : ℕ) → (Fin n → W) → U) (d : ℕ → W) (n : ℕ) :
    disturbanceHistoryRun S x₀ policy d (n + 1) =
      S.tr (disturbanceHistoryRun S x₀ policy d n) (policy n (fun i ↦ d i), d n) :=
  trajectory_succ S x₀ (fun k ↦ (policy k (fun i ↦ d i), d k)) n

/-- Equal disturbance histories give the same current state. -/
theorem disturbanceHistoryRun_eq_of_prefix (S : Cslib.FLTS X (U × W)) (x₀ : X)
    (policy : (n : ℕ) → (Fin n → W) → U) {d e : ℕ → W} {n : ℕ}
    (h : ∀ k < n, d k = e k) :
    disturbanceHistoryRun S x₀ policy d n = disturbanceHistoryRun S x₀ policy e n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : ∀ k < n, d k = e k := fun k hk ↦ h k (Nat.lt_trans hk (Nat.lt_succ_self n))
    have hh : (fun i : Fin n ↦ d i) = (fun i : Fin n ↦ e i) := funext fun i ↦ hp i i.isLt
    rw [disturbanceHistoryRun_succ, disturbanceHistoryRun_succ, ih hp, hh,
      h n (Nat.lt_succ_self n)]

/-- If a policy can win against every disturbance stream, all states reached
by that policy belong to the robust invariant kernel. The supplied disturbance
value extends the empty history when obtaining the initial member. -/
theorem mem_robustSafetyKernel_of_historyPolicy (S : Cslib.FLTS X (U × W))
    (safe : X → Prop) (allowed : X → U → Prop) (x₀ : X) (defaultDisturbance : W)
    (policy : (n : ℕ) → (Fin n → W) → U)
    (win : ∀ (d : ℕ → W) (n : ℕ), safe (disturbanceHistoryRun S x₀ policy d n) ∧
      allowed (disturbanceHistoryRun S x₀ policy d n) (policy n (fun i ↦ d i))) :
    x₀ ∈ robustSafetyKernel S safe allowed := by
  let K : Set X := {x | ∃ (d : ℕ → W) (n : ℕ), disturbanceHistoryRun S x₀ policy d n = x}
  refine ⟨K, ⟨fun _ ↦ defaultDisturbance, 0, disturbanceHistoryRun_zero S x₀ policy _⟩, ?_⟩
  intro x hx
  obtain ⟨d, n, rfl⟩ := hx
  refine ⟨(win d n).1, policy n (fun i ↦ d i), (win d n).2, ?_⟩
  intro w
  let e (k : ℕ) : W := if k = n then w else d k
  have hp : ∀ k < n, d k = e k := fun k hk ↦ by simp [e, Nat.ne_of_lt hk]
  have hh : (fun i : Fin n ↦ d i) = (fun i : Fin n ↦ e i) := funext fun i ↦ hp i i.isLt
  refine ⟨e, n + 1, ?_⟩
  rw [disturbanceHistoryRun_succ, ← disturbanceHistoryRun_eq_of_prefix S x₀ policy hp, ← hh]
  simp [e]

/-- A positional strategy preserving the kernel yields a safe, permitted
trajectory against every disturbance stream from every kernel state. -/
theorem robustSafetyFeedback_trajectory (S : Cslib.FLTS X (U × W)) (safe : X → Prop)
    (allowed : X → U → Prop) (feedback : X → U)
    (hfeedback : ∀ x ∈ robustSafetyKernel S safe allowed,
      allowed x (feedback x) ∧ ∀ w, S.tr x (feedback x, w) ∈ robustSafetyKernel S safe allowed)
    {x₀ : X} (hx₀ : x₀ ∈ robustSafetyKernel S safe allowed) (d : ℕ → W) :
    let closed : Cslib.FLTS X W := ⟨fun x w ↦ S.tr x (feedback x, w)⟩
    ∀ n, let x := trajectory closed x₀ d n
      x ∈ robustSafetyKernel S safe allowed ∧ safe x ∧ allowed x (feedback x) := by
  let closed : Cslib.FLTS X W := ⟨fun x w ↦ S.tr x (feedback x, w)⟩
  have h (n : ℕ) : trajectory closed x₀ d n ∈ robustSafetyKernel S safe allowed := by
    induction n with
    | zero => simpa only [trajectory_zero] using hx₀
    | succ n ih =>
      rw [trajectory_succ]
      exact (hfeedback _ ih).2 (d n)
  exact fun n ↦
    ⟨h n, (robustSafetyKernel_invariant S safe allowed (h n)).1, (hfeedback _ (h n)).1⟩

end ControlTheory
