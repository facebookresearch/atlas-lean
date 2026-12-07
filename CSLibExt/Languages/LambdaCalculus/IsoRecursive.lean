/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Iso-recursive types

The call-by-value lambda calculus with `unit`, function types, binary products and sums, and
iso-recursive types `μX. a`: a fragment of Harper's System FPC of recursive types, *Practical
Foundations for Programming Languages* (2nd ed., Cambridge University Press, 2016), Chapter 20,
with the iso-recursive types of Pierce, *Types and Programming Languages* (MIT Press, 2002),
Chapter 20. `fold` and `unfold` convert between `μX. a` and its unfolding `[X ↦ μX. a] a`.
Harper annotates `fold` with the recursive type and Pierce annotates both `fold` and `unfold`;
here neither is annotated, and neither is `lam`, so the type of a term is not determined by its
syntax.

Pairs, injections and `fold` are eager: they are values only when their components are values,
so a recursive type such as `μL. 1 + Nat × L` holds finite lists. Harper's
`case e {l · x ↪ e₁ | r · y ↪ e₂}` binds a variable in each branch; here `case t f g` takes its
branches as functions, `case t (λx. e₁) (λy. e₂)`, so `lam` is the only term binder.

Types and terms use de Bruijn indices. `Ty.substAt` and `Tm.substAt` substitute for the variable
at a given index, shift the substituted type or term under binders so that its free variables are
not captured, and lower the free variables above that index by one. `Ty.subst` and `Tm.subst` are
the index-`0` cases used by unfolding and beta reduction.

The results here are `Ty.substAt_shift`, the canonical forms of values (`Value.canonical_arr`,
`Value.canonical_mu`, `Value.canonical_prod` and `Value.canonical_sum`), and `progress`: a closed
well-typed term is a value or takes a step. Preservation and safety are in `IsoRecursive.Safety`.
`IsoRecursive.Divergence` gives a closed term of every type whose evaluation never terminates.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive

/-- Types with de Bruijn type variables: the unit type, function types `a → b`, type variables,
recursive types `μX. a`, products `a × b` and sums `a + b`. `mu a` binds variable `0` in `a`; no
other type former binds. -/
inductive Ty : Type
  /-- The unit type. -/
  | unit : Ty
  /-- Function types. -/
  | arr (a b : Ty) : Ty
  /-- A de Bruijn type variable. -/
  | var (n : ℕ) : Ty
  /-- The recursive type `μX. a`, binding `X` as variable `0` in `a`. -/
  | mu (a : Ty) : Ty
  /-- Binary products `a × b`. -/
  | prod (a b : Ty) : Ty
  /-- Binary sums `a + b`. -/
  | sum (a b : Ty) : Ty
  deriving DecidableEq, Repr

/-- Terms with de Bruijn variables: the unit value, variables, abstractions, applications, `fold`
and `unfold`, pairs and their projections `fst` and `snd`, the injections `inl` and `inr`, and
case analysis `case t f g`. `lam t` binds variable `0` in `t`, and it is the only binder: the
branches `f` and `g` of a `case` are functions applied to the injected value. -/
inductive Tm : Type
  /-- The unit value. -/
  | unit : Tm
  /-- A de Bruijn variable. -/
  | var (n : ℕ) : Tm
  /-- Abstraction, binding variable `0` in its body. -/
  | lam (t : Tm) : Tm
  /-- Application. -/
  | app (t u : Tm) : Tm
  /-- Folding into a recursive type. -/
  | fold (t : Tm) : Tm
  /-- Unfolding out of a recursive type. -/
  | unfold (t : Tm) : Tm
  /-- Pairs. -/
  | pair (t u : Tm) : Tm
  /-- The first projection of a pair. -/
  | fst (t : Tm) : Tm
  /-- The second projection of a pair. -/
  | snd (t : Tm) : Tm
  /-- The left injection into a sum. -/
  | inl (t : Tm) : Tm
  /-- The right injection into a sum. -/
  | inr (t : Tm) : Tm
  /-- Case analysis on a sum: `case t f g` applies `f` to the value injected by `inl` and `g` to
  the value injected by `inr`. -/
  | case (t f g : Tm) : Tm
  deriving DecidableEq, Repr

/-- `a.shift d c` adds `d` to each free type variable of `a` with index at
least `c`; indices are counted from outside `a`, so variables bound inside `a`
are unchanged. -/
def Ty.shift : Ty → ℕ → ℕ → Ty
  | .unit, _, _ => .unit
  | .arr a b, d, c => .arr (a.shift d c) (b.shift d c)
  | .var n, d, c => if n < c then .var n else .var (n + d)
  | .mu a, d, c => .mu (a.shift d (c + 1))
  | .prod a b, d, c => .prod (a.shift d c) (b.shift d c)
  | .sum a b, d, c => .sum (a.shift d c) (b.shift d c)

/-- `a.substAt j s` replaces the free type variable `j` of `a` by `s` and
lowers the free type variables above `j` by one; `s` is read in the resulting
context. Under each `mu` crossed, the target index and the free variables of
`s` are shifted up by one, so they are not captured. -/
def Ty.substAt : Ty → ℕ → Ty → Ty
  | .unit, _, _ => .unit
  | .arr a b, j, s => .arr (a.substAt j s) (b.substAt j s)
  | .var n, j, s => if n < j then .var n else if n = j then s else .var (n - 1)
  | .mu a, j, s => .mu (a.substAt (j + 1) (s.shift 1 0))
  | .prod a b, j, s => .prod (a.substAt j s) (b.substAt j s)
  | .sum a b, j, s => .sum (a.substAt j s) (b.substAt j s)

/-- Shifting the free type variables of `a` at or above `c` up by one and then substituting `s`
for variable `c` gives back `a`. -/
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

/-- `a.subst s` substitutes `s` for type variable `0` of `a`, the variable
bound by an enclosing `mu`, and lowers the other free type variables. -/
def Ty.subst (a s : Ty) : Ty := a.substAt 0 s

/-- The unfolding `[X ↦ μX. a] a` of the recursive type `μX. a` with body
`a`. -/
def Ty.unfold (a : Ty) : Ty := a.subst (.mu a)

/-- Typing `HasType Γ t a`, where the context `Γ` is a list of types whose head is variable `0`:
`unit` has type `unit`; `var n` has the type at index `n` of `Γ`; `lam t` has type `a → b` when
`t` has type `b` in `a :: Γ`; `app t u` has type `b` when `t` has type `a → b` and `u` has type
`a`; `fold t` has type `μX. a` when `t` has its unfolding `[X ↦ μX. a] a`, and `unfold t` has that
unfolding when `t` has type `μX. a`; `pair t u` has type `a × b` when `t` has type `a` and `u` has
type `b`, and `fst t` and `snd t` have types `a` and `b` when `t` has type `a × b`; `inl t` and
`inr t` have type `a + b` when `t` has type `a`, respectively `b`; and `case t f g` has type `c`
when `t` has type `a + b`, `f` has type `a → c` and `g` has type `b → c`. -/
inductive HasType : List Ty → Tm → Ty → Prop
  | unit {Γ : List Ty} : HasType Γ .unit .unit
  | var {Γ : List Ty} {n : ℕ} {a : Ty} (h : Γ[n]? = some a) :
      HasType Γ (.var n) a
  | lam {Γ : List Ty} {t : Tm} {a b : Ty}
      (h : HasType (a :: Γ) t b) : HasType Γ (.lam t) (.arr a b)
  | app {Γ : List Ty} {t u : Tm} {a b : Ty}
      (hf : HasType Γ t (.arr a b)) (hu : HasType Γ u a) :
      HasType Γ (.app t u) b
  | fold {Γ : List Ty} {t : Tm} {a : Ty}
      (h : HasType Γ t a.unfold) : HasType Γ (.fold t) (.mu a)
  | unfold {Γ : List Ty} {t : Tm} {a : Ty}
      (h : HasType Γ t (.mu a)) : HasType Γ (.unfold t) a.unfold
  | pair {Γ : List Ty} {t u : Tm} {a b : Ty}
      (ht : HasType Γ t a) (hu : HasType Γ u b) : HasType Γ (.pair t u) (.prod a b)
  | fst {Γ : List Ty} {t : Tm} {a b : Ty}
      (h : HasType Γ t (.prod a b)) : HasType Γ (.fst t) a
  | snd {Γ : List Ty} {t : Tm} {a b : Ty}
      (h : HasType Γ t (.prod a b)) : HasType Γ (.snd t) b
  | inl {Γ : List Ty} {t : Tm} {a b : Ty}
      (h : HasType Γ t a) : HasType Γ (.inl t) (.sum a b)
  | inr {Γ : List Ty} {t : Tm} {a b : Ty}
      (h : HasType Γ t b) : HasType Γ (.inr t) (.sum a b)
  | case {Γ : List Ty} {t f g : Tm} {a b c : Ty}
      (ht : HasType Γ t (.sum a b)) (hf : HasType Γ f (.arr a c))
      (hg : HasType Γ g (.arr b c)) : HasType Γ (.case t f g) c

/-- Values: `unit`, every abstraction, and `fold v`, `pair v w`, `inl v` and `inr v` for values
`v` and `w`. Folds, pairs and injections are eager: they are values only when their components
are. -/
inductive Value : Tm → Prop
  | unit : Value .unit
  | lam (t : Tm) : Value (.lam t)
  | fold {t : Tm} (h : Value t) : Value (.fold t)
  | pair {t u : Tm} (ht : Value t) (hu : Value u) : Value (.pair t u)
  | inl {t : Tm} (h : Value t) : Value (.inl t)
  | inr {t : Tm} (h : Value t) : Value (.inr t)

/-- `t.shift d c` adds `d` to each free variable of `t` with index at least
`c`; indices are counted from outside `t`, so variables bound inside `t` are
unchanged. -/
def Tm.shift : Tm → ℕ → ℕ → Tm
  | .unit, _, _ => .unit
  | .var n, d, c => if n < c then .var n else .var (n + d)
  | .lam t, d, c => .lam (t.shift d (c + 1))
  | .app t u, d, c => .app (t.shift d c) (u.shift d c)
  | .fold t, d, c => .fold (t.shift d c)
  | .unfold t, d, c => .unfold (t.shift d c)
  | .pair t u, d, c => .pair (t.shift d c) (u.shift d c)
  | .fst t, d, c => .fst (t.shift d c)
  | .snd t, d, c => .snd (t.shift d c)
  | .inl t, d, c => .inl (t.shift d c)
  | .inr t, d, c => .inr (t.shift d c)
  | .case t f g, d, c => .case (t.shift d c) (f.shift d c) (g.shift d c)

/-- `t.substAt j u` replaces the free variable `j` of `t` by `u` and lowers
the free variables above `j` by one; `u` is read in the resulting context.
Under each `lam` crossed, the target index and the free variables of `u` are
shifted up by one, so they are not captured. -/
def Tm.substAt : Tm → ℕ → Tm → Tm
  | .unit, _, _ => .unit
  | .var n, j, u => if n < j then .var n else if n = j then u else .var (n - 1)
  | .lam t, j, u => .lam (t.substAt (j + 1) (u.shift 1 0))
  | .app t t', j, u => .app (t.substAt j u) (t'.substAt j u)
  | .fold t, j, u => .fold (t.substAt j u)
  | .unfold t, j, u => .unfold (t.substAt j u)
  | .pair t t', j, u => .pair (t.substAt j u) (t'.substAt j u)
  | .fst t, j, u => .fst (t.substAt j u)
  | .snd t, j, u => .snd (t.substAt j u)
  | .inl t, j, u => .inl (t.substAt j u)
  | .inr t, j, u => .inr (t.substAt j u)
  | .case t f g, j, u => .case (t.substAt j u) (f.substAt j u) (g.substAt j u)

/-- `t.subst u` substitutes `u` for variable `0` of `t`, the variable bound
by an enclosing `lam`, and lowers the other free variables. It is defined for
every term `u`; when `u` is a value (`Value u`), `app (lam t) u` takes one
call-by-value step to `t.subst u` (`Step.beta`). -/
def Tm.subst (t u : Tm) : Tm := t.substAt 0 u

/-- Call-by-value small-step reduction, left to right. Congruences: an application reduces its
function, then its argument once the function is a value; `fold` and `unfold` reduce their
argument; a pair reduces its left component, then its right component once the left one is a
value; `fst`, `snd`, `inl` and `inr` reduce their argument; and `case t f g` reduces its scrutinee
`t` only, never `f` or `g`. Contractions, with `v` and `w` values: `app (lam t) v` steps to
`t.subst v`, `unfold (fold v)` to `v`, `fst (pair v w)` to `v`, `snd (pair v w)` to `w`,
`case (inl v) f g` to `app f v` and `case (inr v) f g` to `app g v`. The selected branch is then
evaluated by `app`. -/
inductive Step : Tm → Tm → Prop
  | appL {t t' u : Tm} (h : Step t t') : Step (.app t u) (.app t' u)
  | appR {t u u' : Tm} (hv : Value t) (h : Step u u') :
      Step (.app t u) (.app t u')
  | beta {t u : Tm} (hu : Value u) :
      Step (.app (.lam t) u) (t.subst u)
  | unfoldL {t t' : Tm} (h : Step t t') : Step (.unfold t) (.unfold t')
  | foldL {t t' : Tm} (h : Step t t') : Step (.fold t) (.fold t')
  | unfoldFold {t : Tm} (h : Value t) : Step (.unfold (.fold t)) t
  | pairL {t t' u : Tm} (h : Step t t') : Step (.pair t u) (.pair t' u)
  | pairR {t u u' : Tm} (hv : Value t) (h : Step u u') :
      Step (.pair t u) (.pair t u')
  | fstL {t t' : Tm} (h : Step t t') : Step (.fst t) (.fst t')
  | sndL {t t' : Tm} (h : Step t t') : Step (.snd t) (.snd t')
  | inlL {t t' : Tm} (h : Step t t') : Step (.inl t) (.inl t')
  | inrL {t t' : Tm} (h : Step t t') : Step (.inr t) (.inr t')
  | caseL {t t' f g : Tm} (h : Step t t') : Step (.case t f g) (.case t' f g)
  | fstPair {v w : Tm} (hv : Value v) (hw : Value w) : Step (.fst (.pair v w)) v
  | sndPair {v w : Tm} (hv : Value v) (hw : Value w) : Step (.snd (.pair v w)) w
  | caseInl {v f g : Tm} (hv : Value v) : Step (.case (.inl v) f g) (.app f v)
  | caseInr {v f g : Tm} (hv : Value v) : Step (.case (.inr v) f g) (.app g v)

namespace Value

/-- Canonical forms at function type: a value of type `a → b`, in any context, is an
abstraction. -/
theorem canonical_arr {Γ : List Ty} {v : Tm} {a b : Ty} (hv : Value v)
    (h : HasType Γ v (.arr a b)) : ∃ t, v = .lam t := by
  cases hv with
  | unit => cases h
  | lam t => exact ⟨t, rfl⟩
  | fold _ => cases h
  | pair _ _ => cases h
  | inl _ => cases h
  | inr _ => cases h

/-- Canonical forms at recursive type: a value of type `μX. a`, in any context, is `fold w` for a
value `w`. -/
theorem canonical_mu {Γ : List Ty} {v : Tm} {a : Ty} (hv : Value v) (h : HasType Γ v (.mu a)) :
    ∃ w, v = .fold w ∧ Value w := by
  cases hv with
  | unit => cases h
  | lam _ => cases h
  | fold hw => exact ⟨_, rfl, hw⟩
  | pair _ _ => cases h
  | inl _ => cases h
  | inr _ => cases h

/-- Canonical forms at product type: a value of type `a × b`, in any context, is a pair of
values. -/
theorem canonical_prod {Γ : List Ty} {v : Tm} {a b : Ty} (hv : Value v)
    (h : HasType Γ v (.prod a b)) : ∃ w₁ w₂, v = .pair w₁ w₂ ∧ Value w₁ ∧ Value w₂ := by
  cases hv with
  | unit => cases h
  | lam _ => cases h
  | fold _ => cases h
  | pair h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | inl _ => cases h
  | inr _ => cases h

/-- Canonical forms at sum type: a value of type `a + b`, in any context, is `inl w` or `inr w`
for a value `w`. -/
theorem canonical_sum {Γ : List Ty} {v : Tm} {a b : Ty} (hv : Value v)
    (h : HasType Γ v (.sum a b)) : (∃ w, v = .inl w ∧ Value w) ∨ (∃ w, v = .inr w ∧ Value w) := by
  cases hv with
  | unit => cases h
  | lam _ => cases h
  | fold _ => cases h
  | pair _ _ => cases h
  | inl hw => exact Or.inl ⟨_, rfl, hw⟩
  | inr hw => exact Or.inr ⟨_, rfl, hw⟩

end Value

/-- Progress generalized over the context, with closedness as a premise. -/
private theorem progressAux {Γ : List Ty} {t : Tm} {a : Ty}
    (h : HasType Γ t a) : Γ = [] → Value t ∨ ∃ t', Step t t' := by
  induction h with
  | unit => intro _; exact Or.inl Value.unit
  | var hmem => intro hempty; subst hempty; rw [List.getElem?_nil] at hmem; cases hmem
  | lam _ _ => intro _; exact Or.inl (Value.lam _)
  | app hf hu ihf ihu =>
      intro hempty; subst hempty
      rcases ihf rfl with hv | ⟨t', hs⟩
      · rcases ihu rfl with huv | ⟨u', hsu⟩
        · obtain ⟨t0, rfl⟩ := Value.canonical_arr hv hf
          exact Or.inr ⟨_, Step.beta huv⟩
        · exact Or.inr ⟨_, Step.appR hv hsu⟩
      · exact Or.inr ⟨_, Step.appL hs⟩
  | fold _ ih =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · exact Or.inl (Value.fold hv)
      · exact Or.inr ⟨_, Step.foldL hs⟩
  | unfold h ih =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · obtain ⟨_, rfl, hw⟩ := Value.canonical_mu hv h
        exact Or.inr ⟨_, Step.unfoldFold hw⟩
      · exact Or.inr ⟨_, Step.unfoldL hs⟩
  | pair _ _ iht ihu =>
      intro hempty; subst hempty
      rcases iht rfl with hv | ⟨t', hs⟩
      · rcases ihu rfl with huv | ⟨u', hsu⟩
        · exact Or.inl (Value.pair hv huv)
        · exact Or.inr ⟨_, Step.pairR hv hsu⟩
      · exact Or.inr ⟨_, Step.pairL hs⟩
  | fst h ih =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · obtain ⟨_, _, rfl, h₁, h₂⟩ := Value.canonical_prod hv h
        exact Or.inr ⟨_, Step.fstPair h₁ h₂⟩
      · exact Or.inr ⟨_, Step.fstL hs⟩
  | snd h ih =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · obtain ⟨_, _, rfl, h₁, h₂⟩ := Value.canonical_prod hv h
        exact Or.inr ⟨_, Step.sndPair h₁ h₂⟩
      · exact Or.inr ⟨_, Step.sndL hs⟩
  | inl _ ih =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · exact Or.inl (Value.inl hv)
      · exact Or.inr ⟨_, Step.inlL hs⟩
  | inr _ ih =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · exact Or.inl (Value.inr hv)
      · exact Or.inr ⟨_, Step.inrL hs⟩
  | case h _ _ ih _ _ =>
      intro hempty; subst hempty
      rcases ih rfl with hv | ⟨t', hs⟩
      · rcases Value.canonical_sum hv h with ⟨_, rfl, hw⟩ | ⟨_, rfl, hw⟩
        · exact Or.inr ⟨_, Step.caseInl hw⟩
        · exact Or.inr ⟨_, Step.caseInr hw⟩
      · exact Or.inr ⟨_, Step.caseL hs⟩

/-- Progress (Harper, Theorem 20.1, part 2): a closed well-typed term of the calculus with
products, sums and recursive types is a value or takes a step. -/
theorem progress {t : Tm} {a : Ty} (h : HasType [] t a) :
    Value t ∨ ∃ t', Step t t' := by
  exact progressAux h rfl

end Cslib.Languages.LambdaCalculus.IsoRecursive
