/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.ActionLogic
import Mathlib.Computability.Language

/-! # Boundary sequents and a noncommutative model of action logic -/

namespace MathlibExt.ActionLogic.Tests

open scoped Computability

variable {V : Type} (a b : Formula V false) (p : Formula V true)

-- The residual right rules accept an empty context, with no Lambek nonemptiness proviso.
example : Derives .malc [] (.under a a) := .underR (.ax (s := .malc) a)
example : Derives .malc [] (.over a a) := .overR (.ax (s := .malc) a)
example : Derives .malc [a, .under a b] b :=
  .underL (s := .malc) (Γ := []) (Δ := []) (.ax (s := .malc) a) (.ax (s := .malc) b)
example : Derives .malc [.over b a, a] b :=
  .overL (s := .malc) (Γ := []) (Δ := []) (.ax (s := .malc) a) (.ax (s := .malc) b)

example : Derives .act [] p.star := .starR₀
example : Derives .act [p, p] p.star := .starR (P := [p]) (.ax (s := .act) p)
  (.starR (P := [p]) (Δ := []) (.ax (s := .act) p) .starR₀)
example : Derives .omega [] p.star := .omegaR (blocks := []) (by simp)
example : Derives .omega [p, p] p.star := by
  apply Derives.omegaR (blocks := [[p], [p]])
  simpa using Derives.ax (s := .omega) p

-- Both premises of the finitary fixed-point rule are derivable for `a = b = 1`.
example : Derives (V := V) .act [.star .one] .one :=
  .starL .oneR (Derives.oneL (Γ := []) (Derives.ax (s := .act) .one))

-- ACT permits an actual cut with an empty cut-in context.
example : Derives (V := V) .act [p] p :=
  .cut (Γ := []) (Δ := [p]) (P := []) .oneR (Derives.oneL (Γ := []) (.ax (s := .act) p))

-- Distinct factor blocks, one empty, contribute their antecedents in order.
example : Derives (V := V) .omega [.one] (.star .one) := by
  apply Derives.omegaR (blocks := [[], [.one]])
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact .oneR
  · exact .ax (s := .omega) _

-- For `a = 1` the n = 0 premise is [] ⊢ 1; the successor step inserts a unit.
example : Derives (V := V) .omega [.star .one] .one := by
  apply Derives.omegaL (Γ := []) (Δ := [])
  intro n
  simp only [List.nil_append, List.append_nil]
  induction n with
  | zero => exact .oneR
  | succ n ih => exact Derives.oneL (Γ := []) ih

-- A concrete star-continuous action lattice: languages with ordered concatenation.
private local instance : Residuation (Language Bool) where
  under x z := {v | ∀ u ∈ x, u ++ v ∈ z}
  over z y := {u | ∀ v ∈ y, u ++ v ∈ z}
  under_iff x y z := by
    constructor
    · intro h v hv u hu; exact h (Language.append_mem_mul hu hv)
    · intro h w hw; obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw; exact h hv u hu
  over_iff x y z := by
    constructor
    · intro h u hu v hv; exact h (Language.append_mem_mul hu hv)
    · intro h w hw; obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw; exact h hu v hv

private theorem languagesContinuous : StarContinuous (KStar.kstar : Language Bool → _) := by
  intro a
  rw [Language.kstar_eq_iSup_pow]
  exact isLUB_iSup

-- Exchange is not a rule: the words [false,true] and [true,false] differ.
example : ¬Derives .omega [.var false, .var true] (.mul (.var true) (.var false)) := by
  intro d
  let ρ : Bool → Language Bool := fun x ↦ {[x]}
  have h := d.sound (Language Bool) KStar.kstar ⟨isActionStar_kstar, languagesContinuous⟩ ρ
  have hw : [false, true] ∈ ρ false * ρ true :=
    Language.append_mem_mul (a := [false]) (b := [true]) rfl rfl
  have order : ρ false * ρ true ≤ ρ true * ρ false := by
    simpa [contextValue, Formula.eval] using h
  have hr : [false, true] ∈ ρ true * ρ false := order hw
  obtain ⟨_, rfl, _, rfl, he⟩ := Language.mem_mul.mp hr
  cases he

end MathlibExt.ActionLogic.Tests
