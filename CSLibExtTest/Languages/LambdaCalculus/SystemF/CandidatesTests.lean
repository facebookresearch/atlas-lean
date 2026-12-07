/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.SystemF.Candidates
import CSLibExt.Languages.LambdaCalculus.SystemF.Parametricity

/-! # Reducibility candidates: closure, introduction and non-vacuity checks -/

namespace Cslib.Languages.LambdaCalculus.SystemF

/-- `(λx : A. x x) (λx : A. x x)`, at any annotation. -/
private def omegaTm {n m : Nat} (A : Ty n) : Tm n m :=
  .app (.lam A (.app (.var 0) (.var 0))) (.lam A (.app (.var 0) (.var 0)))

/-- A term that reduces to itself is not strongly normalizing. -/
private theorem not_sn_of_step_self {α : Type} {r : α → α → Prop} {x : α} (hx : r x x) :
    ¬ Relation.SN r x := by
  intro h
  revert hx
  induction h with
  | intro y _ ih => exact fun hy => ih y hy hy

/-! ### T1: neutral terms -/

-- Variables, applications and type applications are neutral; abstractions are not.
example {n m : Nat} (i : Fin m) (f a : Tm n m) (A : Ty n) (b : Tm n (m + 1))
    (w : Tm (n + 1) m) :
    (Tm.var i : Tm n m).Neutral ∧ (Tm.app f a).Neutral ∧ (Tm.tapp f A).Neutral ∧
      ¬ (Tm.lam A b).Neutral ∧ ¬ (Tm.tabs w).Neutral := by
  exact ⟨trivial, trivial, trivial, id, id⟩

/-! ### T2: the strongly normalizing terms -/

-- The members of the strongly normalizing candidate are exactly the strongly normalizing terms.
example {n m : Nat} (t : Tm n m) : (Candidate.snSet n m).mem t ↔ Relation.SN FullStep t :=
  Iff.rfl

/-! ### T3: neutral normal terms are in every candidate -/

-- The newest term variable is a member of every candidate.
example {n m : Nat} (R : Candidate n (m + 1)) : R.mem (.var 0) := R.mem_var 0

-- With no term variable in scope, the stuck term is still a member of every candidate.
example {n : Nat} (R : Candidate n 0) : R.mem Tm.stuck := R.mem_stuck

-- The stuck term is normal, and it is the polymorphic identity applied to itself.
example : (∀ t' : Tm 0 0, ¬ FullStep Tm.stuck t') ∧ (Tm.stuck : Tm 0 0) = .app polyId polyId :=
  ⟨Tm.stuck_normal, rfl⟩

/-! ### T4: a neutral function blocks the redex -/

-- With the variable `x` as function, a step of `x a` reduces the argument.
example {n : Nat} (a s : Tm n 1) (h : FullStep (.app (.var 0) a) s) :
    ∃ a', FullStep a a' ∧ s = .app (.var 0) a' := by
  exact (FullStep.app_inv_of_neutral (by exact trivial) h).resolve_left
    fun ⟨_, hf, _⟩ => by cases hf

/-! ### T5: variables are members of the constructions -/

-- A variable is a member of every arrow construction.
example {n m : Nat} (R S : Candidate n (m + 1)) : (R.arrow S).mem (.var 0) := by
  exact (R.arrow S).mem_var 0

-- A variable is a member of every universal construction.
example {n m : Nat} (F : Ty n → Candidate n (m + 1) → Candidate n (m + 1)) :
    (Candidate.univ F).mem (.var 0) := (Candidate.univ F).mem_var 0

/-! ### T6: the polymorphic identity -/

-- The polymorphic identity is a member of the universal construction of `R → R`.
example {n m : Nat} : (Candidate.univ fun _ (R : Candidate n m) => R.arrow R).mem polyId :=
  Candidate.tabs_mem_univ _ fun V _ => Candidate.lam_mem_arrow V _ fun _ hu => hu

/-! ### T7: CR1 is not vacuous -/

-- Omega reduces to itself.
example {n m : Nat} (A : Ty n) : FullStep (omegaTm A : Tm n m) (omegaTm A) := FullStep.beta

-- Omega is not strongly normalizing.
example {n m : Nat} (A : Ty n) : ¬ Relation.SN FullStep (omegaTm A : Tm n m) := by
  exact not_sn_of_step_self FullStep.beta

-- So the set of all terms is not a candidate.
example {n m : Nat} : ¬ ∃ R : Candidate n m, ∀ t, R.mem t := by
  exact fun ⟨R, hR⟩ =>
    not_sn_of_step_self (FullStep.beta (A := .all (.var 0))) (R.sn (hR (omegaTm (.all (.var 0)))))

/-! ### T8: CR3 is not vacuous -/

-- The empty set is not a candidate.
example {n m : Nat} : ¬ ∃ R : Candidate n m, ∀ t, ¬ R.mem t := by
  exact fun ⟨R, hR⟩ => hR _ R.mem_stuck

-- With a term variable in scope, the strongly normalizing non-neutral terms are not a candidate.
example {n : Nat} :
    ¬ ∃ R : Candidate n 1, ∀ t, R.mem t ↔ Relation.SN FullStep t ∧ ¬ t.Neutral := by
  exact fun ⟨R, hR⟩ => ((hR _).1 (R.mem_var 0)).2 trivial

/-! ### T9: the universal construction needs an index -/

-- An intersection over an empty index contains Omega, which is not strongly normalizing.
example {n m : Nat} (A : Ty n) (F : Empty → Candidate n m) (V : Empty → Ty n) :
    (∀ i, (F i).mem (.tapp (omegaTm A) (V i))) ∧ ¬ Relation.SN FullStep (omegaTm A : Tm n m) :=
  ⟨fun i => i.elim, not_sn_of_step_self FullStep.beta⟩

/-! ### T10: substitution laws and stability at concrete terms -/

-- Discharging a binder substitutes the argument for the bound variable.
example {n : Nat} (u : Tm n 0) : (Tm.app (.var 0) (.var 0) : Tm n 1).instantiate u = .app u u :=
  rfl

-- Discharging a type binder substitutes into the annotation.
example {n m : Nat} (V : Ty n) :
    (Tm.lam (.var 0) (.var 0) : Tm (n + 1) m).tySubst (Fin.cases V Ty.var) = .lam V (.var 0) :=
  rfl

-- A beta step under a substitution that crosses a binder is still a step.
example {n : Nat} (A : Ty n) (u : Tm n 0) :
    FullStep ((Tm.app (.lam A (.app (.var 0) (.var 1))) (.var 0) : Tm n 1).subst fun _ => u)
      ((Tm.app (.var 0) (.var 0) : Tm n 1).subst fun _ => u) := FullStep.subst FullStep.beta _

end Cslib.Languages.LambdaCalculus.SystemF
