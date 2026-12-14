/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.UnaryNegationFragment

/-!
# Free variables in unary-negation semantics

An element assignment affects realization only at the free slots of a formula.
For a fixed-point application, the body's only free element slot is bound by the
fixed point, so the outer assignment is used only at the argument slot.

## References

* [B. ten Cate and L. Segoufin, *Unary negation* (§2.1, pp. 3–4)][tencate2013unarynegation].
-/

public section

open FirstOrder

namespace UnaryNegation.Formula

variable {L : Language} {M : Type*} [L.Structure M]

/-- With the predicate assignment fixed, agreeing on the free element variables
of a formula suffices for equivalent realization. This holds on raw syntax,
without conditions on negation or on the polarity of fixed-point variables. -/
theorem realize_iff_of_eqOn_freeVars {p n : ℕ} (φ : Formula L p n) :
    ∀ (ρ : Fin p → Set M) (v w : Fin n → M), Set.EqOn v w φ.freeVars →
      (φ.Realize ρ v ↔ φ.Realize ρ w) := by
  induction φ with
  | rel r xs =>
    intro ρ v w h
    have htuple : v ∘ xs = w ∘ xs := funext fun i => h ⟨i, rfl⟩
    simp only [Realize, htuple]
  | equal x y =>
    intro ρ v w h
    have hx : v x = w x := h (Or.inl rfl)
    have hy : v y = w y := h (Or.inr rfl)
    simp only [Realize, hx, hy]
  | pred j x =>
    intro ρ v w h
    have hx : v x = w x := h rfl
    simp only [Realize, hx]
  | conj φ ψ ihφ ihψ =>
    intro ρ v w h
    exact (ihφ ρ v w (fun _ hk => h (Or.inl hk))).and
      (ihψ ρ v w (fun _ hk => h (Or.inr hk)))
  | disj φ ψ ihφ ihψ =>
    intro ρ v w h
    exact (ihφ ρ v w (fun _ hk => h (Or.inl hk))).or
      (ihψ ρ v w (fun _ hk => h (Or.inr hk)))
  | ex φ ih =>
    intro ρ v w h
    have hext (a : M) : Set.EqOn (Fin.snoc v a) (Fin.snoc w a) φ.freeVars := by
      intro k hk
      revert hk
      refine Fin.lastCases ?_ (fun i => ?_) k
      · intro _
        simp only [Fin.snoc_last]
      · intro hi
        simpa only [Fin.snoc_castSucc] using h hi
    exact exists_congr fun a => ih ρ (Fin.snoc v a) (Fin.snoc w a) (hext a)
  | neg φ ih =>
    intro ρ v w h
    exact not_congr (ih ρ v w h)
  | lfp φ x ih =>
    intro ρ v w h
    have hx : v x = w x := h rfl
    simp only [Realize, hx]

end UnaryNegation.Formula
