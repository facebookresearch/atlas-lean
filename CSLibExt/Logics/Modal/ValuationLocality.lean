/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke

/-!
# Valuation locality by modal depth

On a fixed frame, a formula at a world reads valuations only at worlds reachable in at most
its box nesting depth. Atoms are evaluated at the current world; a box consumes one edge
of the path. The frame and valuations need not be finite.
-/

@[expose] public section

namespace Cslib.Modal

universe u v

variable {W : Type u} {Atom : Type v}

/-- The maximum number of nested boxes in a formula. -/
def Formula.boxDepth : Formula Atom → Nat
  | .atom _ | .bot => 0
  | .imp φ ψ => Nat.max φ.boxDepth ψ.boxDepth
  | .box φ => φ.boxDepth + 1

/-- There is an accessibility path of length at most `n` from the first world to the second.
The empty path is allowed at every bound. -/
inductive ReachesWithin (R : W → W → Prop) : Nat → W → W → Prop where
  | refl (n : Nat) (w : W) : ReachesWithin R n w w
  | step {n : Nat} {w v z : W} :
      R w v → ReachesWithin R n v z → ReachesWithin R (n + 1) w z

/-- Increasing the length bound preserves bounded reachability. -/
theorem ReachesWithin.weaken {R : W → W → Prop} {n m : Nat} {w v : W}
    (h : ReachesWithin R n w v) (hm : n ≤ m) : ReachesWithin R m w v := by
  induction h generalizing m with
  | refl => exact .refl _ _
  | step hedge _ ih =>
    cases m with
    | zero => exact (Nat.not_succ_le_zero _ hm).elim
    | succ m => exact .step hedge (ih (Nat.le_of_succ_le_succ hm))

/-- If two models have the same accessibility relation, then at a world `w` they agree on
any formula whose depth-bounded reachable worlds have the same valuations. -/
theorem KripkeModel.satisfies_iff_of_agree_within_depth (M N : KripkeModel W Atom)
    (hR : M.rel = N.rel) (φ : Formula Atom) (w : W)
    (hVal : ∀ v, ReachesWithin M.rel φ.boxDepth w v → ∀ a,
      M.valuation v a ↔ N.valuation v a) : M.Satisfies w φ ↔ N.Satisfies w φ := by
  induction φ generalizing w with
  | atom a => exact hVal w (.refl _ _) a
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    have hφ := ihφ w (fun v hv => hVal v (hv.weaken (Nat.le_max_left _ _)))
    have hψ := ihψ w (fun v hv => hVal v (hv.weaken (Nat.le_max_right _ _)))
    exact ⟨fun h hp => hψ.mp (h (hφ.mpr hp)), fun h hp => hψ.mpr (h (hφ.mp hp))⟩
  | box φ ih =>
    have hNext (v : W) (hv : M.rel w v) : M.Satisfies v φ ↔ N.Satisfies v φ :=
      ih v (fun z hz => hVal z (.step hv hz))
    constructor
    · intro h v hv
      have hv' : M.rel w v := hR.symm ▸ hv
      exact (hNext v hv').mp (h v hv')
    · intro h v hv
      exact (hNext v hv).mpr (h v (hR ▸ hv))

end Cslib.Modal
