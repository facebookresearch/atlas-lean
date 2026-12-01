/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.SystemF.TermSubstitution
public import Cslib.Foundations.Relation.Termination

/-!
# Reducibility candidates for System F

Girard's reducibility candidates for pure System F under full reduction. A term
is neutral when it does not start with an abstraction symbol. A candidate is a
set of strongly normalizing terms that is closed under one-step full reduction
and contains every neutral term all of whose one-step reducts it contains (CR1
to CR3). The strongly normalizing terms form a candidate, and candidates are
closed under the arrow construction and under the universal construction, an
intersection over all types and all candidates. The abstraction lemmas give
the introduction rules of the two constructions.

Girard's candidates of type `U` contain only terms of type `U`. Here a
candidate is a set of raw scoped terms at a fixed scope, typed or not, and the
universal construction takes an arbitrary family of such candidates. The typed
candidates of the source, the interpretation of types and the fundamental lemma
(every typed term under a reducible substitution is reducible) are not
formalized in this module. Every candidate
contains every neutral normal term, in particular every variable and the
closed, ill-typed term `Tm.stuck`, so every candidate is nonempty, also at term
scope zero. Neutrality is Girard's syntactic notion; it differs from the
head-variable neutral terms of the untyped locally nameless calculus and from
the neutral forms of normalization by evaluation.

## Main definitions

* `Tm.Neutral`: neutral terms.
* `Candidate`: reducibility candidates (CR1 to CR3).
* `Candidate.snSet`, `Candidate.arrow`, `Candidate.univ`: the strongly
  normalizing terms, the arrow construction and the universal construction.

## Main statements

* `Candidate.mem_of_neutral_normal`: neutral normal terms are members (CR4).
* `Candidate.lam_mem_arrow`: term abstraction.
* `Candidate.tabs_mem_univ`: type abstraction.

## References

* J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge
  University Press, 1989, Sections 6.2, 6.3, 14.1.3 and 14.2.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemF

namespace Tm

/-- **Neutral terms.** A term is neutral when it does not start with an
abstraction symbol: it is a variable, an application or a type application. -/
def Neutral {n m : Nat} : Tm n m → Prop
  | .var _ => True
  | .app _ _ => True
  | .tapp _ _ => True
  | .lam _ _ => False
  | .tabs _ => False

/-- **A closed neutral normal term.** The polymorphic identity applied to
itself, `(ΛX. λx : X. x) (ΛX. λx : X. x)`. It is ill-typed, neutral and normal,
at every scope. -/
def stuck {n m : Nat} : Tm n m :=
  .app (.tabs (.lam (.var 0) (.var 0))) (.tabs (.lam (.var 0) (.var 0)))

/-- **The stuck term is normal.** No full-reduction step leaves `Tm.stuck`. -/
theorem stuck_normal {n m : Nat} (t' : Tm n m) : ¬ FullStep stuck t' := by
  intro h
  cases h with
  | appFun h => cases h with | tabs h => cases h with | lam h => cases h
  | appArg h => cases h with | tabs h => cases h with | lam h => cases h

end Tm

namespace FullStep

/-- **Steps of an application with a neutral function.** An application whose
function is neutral is not a redex, so each of its steps reduces the function
or the argument. -/
theorem app_inv_of_neutral {n m : Nat} {f a s : Tm n m} (hf : f.Neutral)
    (h : FullStep (.app f a) s) :
    (∃ f', FullStep f f' ∧ s = .app f' a) ∨ (∃ a', FullStep a a' ∧ s = .app f a') := by
  cases h with
  | beta => exact hf.elim
  | appFun h => exact .inl ⟨_, h, rfl⟩
  | appArg h => exact .inr ⟨_, h, rfl⟩

/-- **Steps of a type application with a neutral function.** A type
application whose function is neutral is not a redex, and types do not reduce,
so each of its steps reduces the function. -/
theorem tapp_inv_of_neutral {n m : Nat} {f s : Tm n m} {A : Ty n} (hf : f.Neutral)
    (h : FullStep (.tapp f A) s) : ∃ f', FullStep f f' ∧ s = .tapp f' A := by
  cases h with
  | tyBeta => exact hf.elim
  | tappFun h => exact ⟨_, h, rfl⟩

end FullStep

/-- **The function of a strongly normalizing application.** If an application
is strongly normalizing, so is its function. -/
theorem sn_of_sn_app {n m : Nat} {f a : Tm n m} (h : Relation.SN FullStep (.app f a)) :
    Relation.SN FullStep f := by
  exact (Relation.SN.onFun_of_image (f := fun g => Tm.app g a) h).of_le fun _ _ hs => .appFun hs

/-- **The function of a strongly normalizing type application.** If a type
application is strongly normalizing, so is its function. -/
theorem sn_of_sn_tapp {n m : Nat} {f : Tm n m} {A : Ty n}
    (h : Relation.SN FullStep (.tapp f A)) : Relation.SN FullStep f := by
  exact (Relation.SN.onFun_of_image (f := fun g => Tm.tapp g A) h).of_le fun _ _ hs => .tappFun hs

/-- **A body with a strongly normalizing instance.** If discharging the binder
of a body by some argument gives a strongly normalizing term, the body is
strongly normalizing. -/
theorem sn_of_sn_instantiate {n m : Nat} {b : Tm n (m + 1)} {u : Tm n m}
    (h : Relation.SN FullStep (b.instantiate u)) : Relation.SN FullStep b := by
  exact (Relation.SN.onFun_of_image (f := fun c => c.instantiate u) h).of_le
    fun _ _ hs => hs.subst (Fin.cases u Tm.var)

/-- **A type-abstraction body with a strongly normalizing instance.** If
discharging the type binder of a body by some type gives a strongly normalizing
term, the body is strongly normalizing. -/
theorem sn_of_sn_tyInstantiate {n m : Nat} {w : Tm (n + 1) m} {V : Ty n}
    (h : Relation.SN FullStep (w.tySubst (Fin.cases V Ty.var))) :
    Relation.SN FullStep w := by
  exact (Relation.SN.onFun_of_image (f := fun c => c.tySubst (Fin.cases V Ty.var)) h).of_le
    fun _ _ hs => hs.tySubst (Fin.cases V Ty.var)

/-- **Reducibility candidates.** A reducibility candidate at scope `(n, m)` is
a set of terms whose members are strongly normalizing (CR1), whose members
reduce only to members (CR2), and which contains every neutral term all of
whose one-step reducts it contains (CR3). -/
structure Candidate (n m : Nat) where
  /-- Membership of a term in the candidate. -/
  mem : Tm n m → Prop
  /-- (CR1) Every member is strongly normalizing. -/
  sn : ∀ {t : Tm n m}, mem t → Relation.SN FullStep t
  /-- (CR2) A one-step reduct of a member is a member. -/
  step_closed : ∀ {t t' : Tm n m}, mem t → FullStep t t' → mem t'
  /-- (CR3) A neutral term whose one-step reducts are all members is a member. -/
  neutral_closed : ∀ {t : Tm n m}, t.Neutral → (∀ t', FullStep t t' → mem t') → mem t

namespace Candidate

variable {n m : Nat}

/-- **Candidates are determined by their members.** -/
@[ext] theorem ext {R S : Candidate n m} (h : ∀ t, R.mem t ↔ S.mem t) : R = S := by
  cases R
  cases S
  congr
  funext t
  exact propext (h t)

/-- **Neutral normal terms are members (CR4).** A neutral term with no one-step
reduct is a member of every candidate. -/
theorem mem_of_neutral_normal (R : Candidate n m) {t : Tm n m} (hn : t.Neutral)
    (hnf : ∀ t', ¬ FullStep t t') : R.mem t := by
  exact R.neutral_closed hn fun t' h => (hnf t' h).elim

/-- **Variables are members.** Every term variable is a member of every
candidate. -/
theorem mem_var (R : Candidate n m) (i : Fin m) : R.mem (.var i) := by
  exact R.mem_of_neutral_normal trivial fun _ h => by cases h

/-- **The stuck term is a member.** `Tm.stuck` is a member of every candidate,
at every scope. -/
theorem mem_stuck (R : Candidate n m) : R.mem Tm.stuck := by
  exact R.mem_of_neutral_normal trivial Tm.stuck_normal

/-- **Candidates are nonempty.** -/
theorem nonempty (R : Candidate n m) : ∃ t, R.mem t := ⟨_, R.mem_stuck⟩

/-- **The strongly normalizing terms.** The strongly normalizing terms form a
candidate. -/
def snSet (n m : Nat) : Candidate n m where
  mem := Relation.SN FullStep
  sn := id
  step_closed := fun h hs => h.of_rel hs
  neutral_closed := fun _ h => Relation.SN.intro h

/-- **The arrow construction.** For candidates `R` and `S`, the terms `t` such
that `t u` is a member of `S` for every member `u` of `R` form a candidate. -/
def arrow (R S : Candidate n m) : Candidate n m where
  mem t := ∀ u, R.mem u → S.mem (.app t u)
  sn := fun ht =>
    have ⟨u, hu⟩ := R.nonempty
    sn_of_sn_app (S.sn (ht u hu))
  step_closed := fun ht hs u hu => S.step_closed (ht u hu) (.appFun hs)
  neutral_closed := by
    intro t hn h u hu
    induction R.sn hu with
    | intro u _ ih =>
      refine S.neutral_closed trivial fun s hs => ?_
      rcases FullStep.app_inv_of_neutral hn hs with ⟨t', ht', rfl⟩ | ⟨u', hu', rfl⟩
      · exact h t' ht' u hu
      · exact ih u' hu' (R.step_closed hu hu')

/-- **Membership in the arrow construction.** -/
theorem mem_arrow {R S : Candidate n m} {t : Tm n m} :
    (arrow R S).mem t ↔ ∀ u, R.mem u → S.mem (.app t u) := Iff.rfl

/-- **The universal construction.** For a family `F` of candidates indexed by a
type and a candidate, the terms `t` such that `t V` is a member of `F V R` for
every type `V` and every candidate `R` form a candidate. -/
def univ (F : Ty n → Candidate n m → Candidate n m) : Candidate n m where
  mem t := ∀ V R, (F V R).mem (.tapp t V)
  sn := fun ht => sn_of_sn_tapp ((F (.all (.var 0)) (snSet n m)).sn (ht _ _))
  step_closed := fun ht hs V R => (F V R).step_closed (ht V R) (.tappFun hs)
  neutral_closed := fun hn h V R => (F V R).neutral_closed trivial fun s hs => by
    obtain ⟨t', ht', rfl⟩ := FullStep.tapp_inv_of_neutral hn hs
    exact h t' ht' V R

/-- **Membership in the universal construction.** -/
theorem mem_univ {F : Ty n → Candidate n m → Candidate n m} {t : Tm n m} :
    (univ F).mem t ↔ ∀ V R, (F V R).mem (.tapp t V) := Iff.rfl

/-- **Term abstraction.** If every instance of a body by a member of `R` is a
member of `S`, the abstraction `λx : A. b` is a member of the arrow
construction of `R` and `S` (Girard, Lafont and Taylor, Section 6.3.2). -/
theorem lam_mem_arrow {R S : Candidate n m} (A : Ty n) (b : Tm n (m + 1))
    (h : ∀ u, R.mem u → S.mem (b.instantiate u)) : (arrow R S).mem (.lam A b) := by
  intro u hu
  have hb : Relation.SN FullStep b := sn_of_sn_instantiate (S.sn (h u hu))
  induction hb generalizing u with
  | intro b _ ihb =>
    induction R.sn hu with
    | intro u _ ihu =>
      refine S.neutral_closed trivial fun s hs => ?_
      cases hs with
      | beta => exact h u hu
      | appFun hf =>
        cases hf with
        | lam hb' =>
          exact ihb _ hb' (fun v hv => S.step_closed (h v hv) (hb'.subst _)) u hu
      | appArg hu' => exact ihu _ hu' (R.step_closed hu hu')

/-- **Type abstraction.** If the instance of a body by every type `V` is a
member of `F V R` for every candidate `R`, the type abstraction `ΛX. w` is a
member of the universal construction of `F` (Girard, Lafont and Taylor,
Section 14.2.2). -/
theorem tabs_mem_univ {F : Ty n → Candidate n m → Candidate n m} (w : Tm (n + 1) m)
    (h : ∀ V R, (F V R).mem (w.tySubst (Fin.cases V Ty.var))) :
    (univ F).mem (.tabs w) := by
  intro V R
  have hw : Relation.SN FullStep w := sn_of_sn_tyInstantiate ((F V R).sn (h V R))
  induction hw with
  | intro w _ ih =>
    refine (F V R).neutral_closed trivial fun s hs => ?_
    cases hs with
    | tyBeta => exact h V R
    | tappFun hf =>
      cases hf with
      | tabs hw' =>
        exact ih _ hw' fun V' R' => (F V' R').step_closed (h V' R')
          (hw'.tySubst (Fin.cases V' Ty.var))

end Candidate

end Cslib.Languages.LambdaCalculus.SystemF
