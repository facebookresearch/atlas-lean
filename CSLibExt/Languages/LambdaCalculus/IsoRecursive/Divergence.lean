/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive.Safety

/-!
# Iso-recursive types: a closed term of every type that never terminates

Harper, *Practical Foundations for Programming Languages* (2nd ed., Cambridge University Press,
2016), Section 20.3: the self type `self(τ) = μX. X → τ` holds terms that can be applied to
themselves. With `self{τ}(x.e) = fold (λx. e)` and `unroll e = (unfold e) e`, Harper's derived
rules (20.4a) and (20.4b) type them, and `unroll (self{τ}(y.e))` reduces to
`[self{τ}(y.e)/y] e`. General recursion is then definable; in particular the term
`fix{τ}(x.x) = unroll (self{τ}(y. unroll y))` has every type `τ` and its evaluation never
terminates. With the safety theorem of `IsoRecursive.Safety`, recursive types give a calculus
that is safe but not normalizing.

## Main results

- `Ty.substAt_shift` and `selfTy_unfold`: the unfolding of `self(τ)` is `self(τ) → τ`;
- `HasType.selfIntro` and `HasType.unroll`: the derived rules (20.4a) and (20.4b);
- `unroll_selfIntro`: the reduction of `unroll (self{τ}(y.e))`;
- `fixSelf_hasType`, `fixSelf_steps`, `fixSelf_not_normalizable`, `fixSelf_not_SN` and
  `typed_not_terminating`;
- `safety_without_normalization`: preservation, progress, and a closed term of every type that
  never reaches a normal form.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive

/-- Shifting the free type variables of `a` at or above `c` up by one and then substituting `s`
for variable `c` gives back `a`: after the shift, variable `c` does not occur in `a`. -/
theorem Ty.substAt_shift (a : Ty) (c : ℕ) (s : Ty) : (a.shift 1 c).substAt c s = a := by
  induction a generalizing c s with
  | unit => rfl
  | arr a b iha ihb => simp [Ty.shift, Ty.substAt, iha, ihb]
  | var n =>
      by_cases h : n < c
      · simp [Ty.shift, Ty.substAt, h]
      · have h₁ : ¬ n + 1 < c := by omega
        have h₂ : n + 1 ≠ c := by omega
        simp [Ty.shift, Ty.substAt, h, h₁, h₂]
  | mu a ih => simp [Ty.shift, Ty.substAt, ih]
  | prod a b iha ihb => simp [Ty.shift, Ty.substAt, iha, ihb]
  | sum a b iha ihb => simp [Ty.shift, Ty.substAt, iha, ihb]

/-- The self type `self(τ) = μX. X → τ` of terms that can be applied to themselves; the free type
variables of `τ` are shifted under the binder. -/
def selfTy (τ : Ty) : Ty := .mu (.arr (.var 0) (τ.shift 1 0))

/-- The unfolding of the self type: `[X ↦ self(τ)] (X → τ)` is `self(τ) → τ`. -/
theorem selfTy_unfold (τ : Ty) : (Ty.arr (.var 0) (τ.shift 1 0)).unfold = .arr (selfTy τ) τ := by
  simp [Ty.unfold, Ty.subst, Ty.substAt, selfTy, Ty.substAt_shift]

/-- `self{τ}(x.e) = fold (λx. e)`: the body `e` binds variable `0`, which stands for the term
itself. -/
def selfIntro (e : Tm) : Tm := .fold (.lam e)

/-- `unroll e = (unfold e) e`: the term `e` of a self type applied to itself. -/
def unroll (e : Tm) : Tm := .app (.unfold e) e

/-- Harper's derived rule (20.4a): if `e` has type `τ` in `Γ` extended by `self(τ)`, then
`self{τ}(x.e)` has type `self(τ)` in `Γ`. -/
theorem HasType.selfIntro {Γ : List Ty} {e : Tm} {τ : Ty} (h : HasType (selfTy τ :: Γ) e τ) :
    HasType Γ (selfIntro e) (selfTy τ) := by
  refine HasType.fold ?_
  rw [selfTy_unfold]
  exact HasType.lam h

/-- Harper's derived rule (20.4b): if `e` has type `self(τ)` in `Γ`, then `unroll e` has type `τ`
in `Γ`. -/
theorem HasType.unroll {Γ : List Ty} {e : Tm} {τ : Ty} (h : HasType Γ e (selfTy τ)) :
    HasType Γ (unroll e) τ := by
  have hu := HasType.unfold (a := .arr (.var 0) (τ.shift 1 0)) h
  rw [selfTy_unfold] at hu
  exact HasType.app hu h

/-- For every body `e`, `unroll (self{τ}(y.e))` reduces to `[self{τ}(y.e)/y] e`, the body with the
term itself substituted for variable `0`. -/
theorem unroll_selfIntro (e : Tm) :
    Relation.ReflTransGen Step (unroll (selfIntro e)) (e.subst (selfIntro e)) := by
  exact .head (Step.appL (Step.unfoldFold (Value.lam e)))
    (.single (Step.beta (Value.fold (Value.lam e))))

/-- Harper's term `fix{τ}(x.x) = unroll (self{τ}(y. unroll y))`. -/
def fixSelf : Tm := unroll (selfIntro (unroll (.var 0)))

/-- `fix{τ}(x.x)` is a closed term of every type `τ`. -/
theorem fixSelf_hasType (τ : Ty) : HasType [] fixSelf τ := by
  exact HasType.unroll (HasType.selfIntro (HasType.unroll (HasType.var rfl)))

/-- `fix{τ}(x.x)` returns to itself in two steps, through the term `ω (fold ω)` with
`ω = λx. unroll x`. -/
theorem fixSelf_steps :
    Step fixSelf (.app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0)))) ∧
      Step (.app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0)))) fixSelf := by
  exact ⟨Step.appL (Step.unfoldFold (Value.lam _)), Step.beta (Value.fold (Value.lam _))⟩

/-- The evaluation of `fix{τ}(x.x)` never terminates: no term that it reduces to is in normal
form. -/
theorem fixSelf_not_normalizable : ¬ Relation.Normalizable Step fixSelf := by
  rintro ⟨n, hn, hnorm⟩
  obtain ⟨h₁, h₂⟩ := fixSelf_steps
  have key : ∀ x, Relation.ReflTransGen Step fixSelf x →
      x = fixSelf ∨ x = .app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0))) := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hst ih =>
        rcases ih with rfl | rfl
        · exact Or.inr (Step.deterministic hst h₁)
        · exact Or.inl (Step.deterministic hst h₂)
  rcases key n hn with rfl | rfl
  · exact hnorm ⟨_, h₁⟩
  · exact hnorm ⟨_, h₂⟩

/-- `fix{τ}(x.x)` is not strongly normalizing: it is not accessible for the converse of `Step`, so
reduction from it does not always terminate. -/
theorem fixSelf_not_SN : ¬ Relation.SN Step fixSelf := by
  obtain ⟨h₁, h₂⟩ := fixSelf_steps
  have key : ∀ x, Acc (fun a b => Step b a) x →
      x ≠ fixSelf ∧ x ≠ .app (.lam (unroll (.var 0))) (selfIntro (unroll (.var 0))) := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      constructor
      · rintro rfl
        exact (ih _ h₁).2 rfl
      · rintro rfl
        exact (ih _ h₂).1 rfl
  intro h
  exact (key _ h).1 rfl

/-- Not every closed term that has a type is strongly normalizing. -/
theorem typed_not_terminating :
    ¬ ∀ (t : Tm) (a : Ty), HasType [] t a → Relation.SN Step t := by
  intro h
  exact fixSelf_not_SN (h fixSelf .unit (fixSelf_hasType .unit))

/-- Safety without normalization (Harper, Theorem 20.1 and Section 20.3): reduction preserves
types in every context; a closed term that has a type is a value or takes a step; and the closed
term `fix{τ}(x.x)` has every type `τ` while its evaluation never reaches a normal form. -/
theorem safety_without_normalization :
    (∀ (Γ : List Ty) (t t' : Tm) (a : Ty), HasType Γ t a → Step t t' → HasType Γ t' a) ∧
      (∀ (t : Tm) (a : Ty), HasType [] t a → Value t ∨ ∃ t', Step t t') ∧
      (∀ τ : Ty, HasType [] fixSelf τ) ∧ ¬ Relation.Normalizable Step fixSelf := by
  exact ⟨fun _ _ _ _ ht hs => preservation ht hs, fun _ _ ht => progress ht, fixSelf_hasType,
    fixSelf_not_normalizable⟩

end Cslib.Languages.LambdaCalculus.IsoRecursive
