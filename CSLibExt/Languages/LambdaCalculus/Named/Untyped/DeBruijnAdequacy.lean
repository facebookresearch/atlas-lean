/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Untyped.LocallyNamelessBridge
public import CSLibExt.Languages.LambdaCalculus.Named.Untyped.LocallyNamelessCommute

/-!
# Named, de Bruijn and locally nameless λ-terms

CSLib's named untyped λ-terms (`Cslib.LambdaCalculus.Named.Untyped.Term`) translate to its
locally nameless terms by `LocallyNamelessBridge.toLocallyNameless`, written `⌜t⌝` below, and
locally nameless terms translate to the untyped de Bruijn terms
`Cslib.Languages.LambdaCalculus.CEK.Tm` in a naming context by
`DeBruijn.Untyped.LocallyNamelessBridge.ofLocallyNameless`. This file
adds what the adequacy of the three representations still needs and states it in one theorem
(A. Charguéraud, *The locally nameless representation*, Journal of Automated Reasoning 49(3),
2012, Sections 2.1, 2.3, 2.4 and 3):

* `toLocallyNamelessIn ℓ t`: the translation `⌜t⌝_ℓ` in a list `ℓ` of enclosing binders,
  innermost first, sending a name to the index of its first occurrence in `ℓ` and to a free
  variable otherwise; `toLocallyNamelessIn_nil` shows `⌜t⌝_[] = ⌜t⌝`;
* `open_toLocallyNameless_abs`: if `⌜λx. t⌝ = abs s`, opening `s` with `⌜u⌝` gives `⌜t[x := u]⌝`;
* `toDeBruijn names t`: the de Bruijn form of a named term whose free names lie in `names`,
  through its locally nameless form, with `alphaEquiv_iff_toDeBruijn_eq`,
  `scopedAt_toDeBruijn` and `exists_toDeBruijn_eq`: α-classes of such named terms correspond to
  the de Bruijn terms scoped at the length of `names`, and closed named terms to closed de Bruijn
  terms when `names` is empty;
* `named_deBruijn_locallyNameless_adequacy`: the five parts together.

Every statement about locally closed terms, α-equivalence, substitution or β-reduction assumes
that every finite set of names misses some name (`[HasFresh Var]`), as the translations' own
results do.
-/

@[expose] public section

namespace Cslib.LambdaCalculus.Named.Untyped.Adequacy

open Cslib.LambdaCalculus.Named.Untyped.LocallyNamelessBridge
open Cslib.Languages.LambdaCalculus.CEK (Tm)
open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

universe u

/-! ### The translation in a context of binders -/

/-- **Translation in a context of enclosing binders.** For a list `ℓ` of names, the enclosing
binders from innermost outward, the locally nameless form `⌜t⌝_ℓ` of a named term `t`: a name `x`
becomes `bvar i` if it first occurs in `ℓ` at position `i` and `fvar x` otherwise,
`⌜λx. t⌝_ℓ = abs ⌜t⌝_{x :: ℓ}` and `⌜t₁ t₂⌝_ℓ = app ⌜t₁⌝_ℓ ⌜t₂⌝_ℓ`.

Source: A. Charguéraud, *The locally nameless representation*, Journal of Automated Reasoning
49(3), 2012, Section 2.4, where `λx. x y` becomes `λ. 0 y`; the context form is that of the
planned page "Named, de Bruijn and locally nameless lambda terms". -/
def toLocallyNamelessIn {Var : Type u} [DecidableEq Var] :
    List Var → Term Var → LocallyNameless.Untyped.Term Var
  | ℓ, .var x => if x ∈ ℓ then .bvar (ℓ.idxOf x) else .fvar x
  | ℓ, .abs x m => .abs (toLocallyNamelessIn (x :: ℓ) m)
  | ℓ, .app m n => .app (toLocallyNamelessIn ℓ m) (toLocallyNamelessIn ℓ n)

/-- **Closing a list of names.** `closeFrom k ℓ M` closes the names of `ℓ` in `M` one after the
other, the `j`-th name of `ℓ` at index `k + j`. -/
def closeFrom {Var : Type u} [DecidableEq Var] :
    ℕ → List Var → LocallyNameless.Untyped.Term Var → LocallyNameless.Untyped.Term Var
  | _, [], M => M
  | k, y :: ℓ, M => closeFrom (k + 1) ℓ (M⟦k ↜ y⟧)

theorem closeFrom_bvar {Var : Type u} [DecidableEq Var] (k i : ℕ) (ℓ : List Var) :
    closeFrom k ℓ (.bvar i) = .bvar i := by
  induction ℓ generalizing k with
  | nil => rfl
  | cons y ℓ ih => exact ih (k + 1)

theorem closeFrom_fvar {Var : Type u} [DecidableEq Var] (k : ℕ) (ℓ : List Var) (x : Var) :
    closeFrom k ℓ (.fvar x) = if x ∈ ℓ then .bvar (k + ℓ.idxOf x) else .fvar x := by
  induction ℓ generalizing k with
  | nil => simp [closeFrom]
  | cons y ℓ ih =>
    simp only [closeFrom, LocallyNameless.Untyped.Term.closeRec_fvar]
    by_cases hyx : y = x
    · subst hyx
      simp [closeFrom_bvar]
    · simp only [hyx, ↓reduceIte]
      rw [ih]
      have hxy : x ≠ y := Ne.symm hyx
      simp only [List.mem_cons, hxy, false_or, List.idxOf_cons_ne _ hyx]
      split <;> simp [Nat.add_assoc, Nat.add_comm 1]

theorem closeFrom_abs {Var : Type u} [DecidableEq Var] (k : ℕ) (ℓ : List Var)
    (M : LocallyNameless.Untyped.Term Var) :
    closeFrom k ℓ (.abs M) = .abs (closeFrom (k + 1) ℓ M) := by
  induction ℓ generalizing k M with
  | nil => rfl
  | cons y ℓ ih => exact ih (k + 1) _

theorem closeFrom_app {Var : Type u} [DecidableEq Var] (k : ℕ) (ℓ : List Var)
    (M N : LocallyNameless.Untyped.Term Var) :
    closeFrom k ℓ (.app M N) = .app (closeFrom k ℓ M) (closeFrom k ℓ N) := by
  induction ℓ generalizing k M N with
  | nil => rfl
  | cons y ℓ ih => exact ih (k + 1) _ _

/-- **The context translation closes the context.** For every list `ℓ` of names and every named
term `t`, `⌜t⌝_ℓ` is `⌜t⌝` with the `j`-th name of `ℓ` closed at index `j`, one after the
other. -/
theorem toLocallyNamelessIn_eq_closeFrom {Var : Type u} [DecidableEq Var] (ℓ : List Var)
    (m : Term Var) : toLocallyNamelessIn ℓ m = closeFrom 0 ℓ (toLocallyNameless m) := by
  induction m generalizing ℓ with
  | var x => simp [toLocallyNamelessIn, toLocallyNameless, closeFrom_fvar]
  | abs x m ih =>
    simp only [toLocallyNamelessIn, toLocallyNameless, closeFrom_abs, ih]
    rfl
  | app m n ihm ihn => simp only [toLocallyNamelessIn, toLocallyNameless, closeFrom_app, ihm, ihn]

/-- **The context translation in the empty context.** For every named term `t`,
`⌜t⌝_[] = ⌜t⌝`: with no enclosing binders, the context translation is CSLib's translation
`toLocallyNameless`, which closes each binder's name at index `0`. -/
theorem toLocallyNamelessIn_nil {Var : Type u} [DecidableEq Var] (m : Term Var) :
    toLocallyNamelessIn [] m = toLocallyNameless m := by
  rw [toLocallyNamelessIn_eq_closeFrom]
  rfl

/-! ### Opening the translation of an abstraction -/

/-- **Opening the translation of an abstraction.** Assume that every finite set of names misses
some name. If the translation of `λx. t` is `abs s`, then opening `s` with the translation of a
named term `u`, replacing the index of the outermost binder by it, gives the translation of
`t[x := u]`, CSLib's capture-avoiding substitution of `u` for `x` in `t`.

Source: A. Charguéraud, *The locally nameless representation*, Journal of Automated Reasoning
49(3), 2012, Section 3.7, the lemma subst intro: `t^u = [x → u](t^x)` when `x` is not free in
`t`; derived here from `toLocallyNameless_subst`. -/
theorem open_toLocallyNameless_abs {Var : Type u} [DecidableEq Var] [HasFresh Var] {x : Var}
    {m u : Term Var} {s : LocallyNameless.Untyped.Term Var}
    (h : toLocallyNameless (.abs x m) = .abs s) :
    s ^ toLocallyNameless u = toLocallyNameless (m[x := u]) := by
  simp only [toLocallyNameless, LocallyNameless.Untyped.Term.abs.injEq] at h
  subst h
  rw [toLocallyNameless_subst]
  exact LocallyNameless.Untyped.Term.close_openRec_to_subst _ _ x 0 (toLocallyNameless_lc m)
    (toLocallyNameless_lc u)

/-! ### Named terms as de Bruijn terms -/

/-- **De Bruijn form of a named term.** For a list `names` ordering the free names, the de Bruijn
term of a named term `t`: the de Bruijn form, in the context `names`, of its locally nameless
translation. Under `k` binders a bound name becomes the index of its binder and a free name `x`
the index `k + i` for its position `i` in `names`, as when the context of binders is extended
by `names`.

Source: A. Charguéraud, *The locally nameless representation*, Journal of Automated Reasoning
49(3), 2012, Section 2.3, where `λx. ((λy. y x) x)` becomes `λ. ((λ. 0 1) 0)`. -/
def toDeBruijn {Var : Type u} [DecidableEq Var] (names : List Var) (m : Term Var) : Tm :=
  DeBruijn.Untyped.LocallyNamelessBridge.ofLocallyNameless names (toLocallyNameless m)

/-- **De Bruijn forms are well scoped.** Assume that every finite set of names misses some name.
If every free name of the named term `t` lies in `names`, its de Bruijn form is scoped at the
length of `names`: every free index is below it. -/
theorem scopedAt_toDeBruijn {Var : Type u} [DecidableEq Var] [HasFresh Var]
    {names : List Var} {m : Term Var} (hfv : ∀ x ∈ m.fv, x ∈ names) :
    DeBruijn.Untyped.LocallyNamelessBridge.scopedAt names.length (toDeBruijn names m) := by
  have := DeBruijn.Untyped.LocallyNamelessBridge.scopedAt_ofLocallyNamelessAux (depth := 0)
    ((LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr (toLocallyNameless_lc m))
    (by simpa using hfv)
  rwa [Nat.zero_add] at this

/-- **α-equivalence is equality of de Bruijn forms.** Assume that every finite set of names misses
some name. For named terms `t` and `t'` whose free names lie in `names`, `t` and `t'` are
α-equivalent if and only if their de Bruijn forms in `names` are equal. -/
theorem alphaEquiv_iff_toDeBruijn_eq {Var : Type u} [DecidableEq Var] [HasFresh Var]
    {names : List Var} {m n : Term Var} (hm : ∀ x ∈ m.fv, x ∈ names)
    (hn : ∀ x ∈ n.fv, x ∈ names) : m =α n ↔ toDeBruijn names m = toDeBruijn names n := by
  rw [alphaEquiv_iff_toLocallyNameless_eq]
  constructor
  · intro h
    simp only [toDeBruijn, h]
  · intro h
    have hm' := DeBruijn.Untyped.LocallyNamelessBridge.toLocallyNameless_ofLocallyNameless
      (toLocallyNameless_lc m) (by simpa using hm)
    have hn' := DeBruijn.Untyped.LocallyNamelessBridge.toLocallyNameless_ofLocallyNameless
      (toLocallyNameless_lc n) (by simpa using hn)
    rw [← hm', ← hn']
    exact congrArg _ h

/-- **Every well-scoped de Bruijn term is a de Bruijn form.** Assume that every finite set of names
misses some name, and that `names` has no repetition. Every de Bruijn term scoped at the length
of `names` is the de Bruijn form of a named term whose free names lie in `names`. -/
theorem exists_toDeBruijn_eq {Var : Type u} [DecidableEq Var] [HasFresh Var]
    {names : List Var} (hnodup : names.Nodup) {d : Tm}
    (hd : DeBruijn.Untyped.LocallyNamelessBridge.scopedAt names.length d) :
    ∃ m : Term Var, (∀ x ∈ m.fv, x ∈ names) ∧ toDeBruijn names m = d := by
  obtain ⟨m, hm⟩ := exists_toLocallyNameless_eq
    (DeBruijn.Untyped.LocallyNamelessBridge.toLocallyNameless_lc (names := names) hd)
  refine ⟨m, fun x hx => ?_, ?_⟩
  · rw [← fv_toLocallyNameless, hm] at hx
    exact DeBruijn.Untyped.LocallyNamelessBridge.mem_of_mem_fv_toLocallyNamelessAux hx
  · rw [toDeBruijn, hm]
    exact DeBruijn.Untyped.LocallyNamelessBridge.ofLocallyNameless_toLocallyNameless hnodup hd

/-! ### Adequacy -/

/-- **Adequacy of named, locally nameless and de Bruijn terms.** Assume that every finite set of
names misses some name. Write `⌜t⌝` for the locally nameless form of a named term `t`
(`toLocallyNameless`, which is `⌜t⌝_[]`, `toLocallyNamelessIn_nil`).
1. Named terms `t` and `t'` are α-equivalent if and only if `⌜t⌝ = ⌜t'⌝`.
2. Every `⌜t⌝` is locally closed, and every locally closed term is `⌜t⌝` for some `t`.
3. `⌜t[x := u]⌝ = ⌜t⌝[x := ⌜u⌝]` for capture-avoiding substitution, and if `⌜λx. t⌝ = abs s`
   then opening `s` with `⌜u⌝` gives `⌜t[x := u]⌝`.
4. One-step β-reduction of named terms (`NamedBeta`, closed under α-equivalence) holds between
   `t` and `t'` if and only if `⌜t⌝` reduces to `⌜t'⌝` in one step of full β-reduction of locally
   nameless terms.
5. For every list `names` without repetition, α-equivalence of named terms whose free names lie
   in `names` is equality of their de Bruijn forms in `names`, those forms are scoped at the
   length of `names`, and every de Bruijn term so scoped is such a form; with `names = []` this
   relates closed named terms and closed de Bruijn terms.

Source: A. Charguéraud, *The locally nameless representation*, Journal of Automated Reasoning
49(3), 2012, Sections 2.1, 2.3, 2.4 and 3; the theorem is that of the planned page "Named, de Bruijn
and locally nameless lambda terms", which writes it out, and is derived here from the
translations' results. -/
theorem named_deBruijn_locallyNameless_adequacy {Var : Type u} [DecidableEq Var]
    [HasFresh Var] :
    (∀ m n : Term Var, m =α n ↔ toLocallyNameless m = toLocallyNameless n) ∧
      ((∀ m : Term Var, (toLocallyNameless m).LC) ∧
        ∀ t : LocallyNameless.Untyped.Term Var, t.LC → ∃ m, toLocallyNameless m = t) ∧
      ((∀ (m u : Term Var) (x : Var),
          toLocallyNameless (m[x := u]) = (toLocallyNameless m)[x := toLocallyNameless u]) ∧
        ∀ (x : Var) (m u : Term Var) (s : LocallyNameless.Untyped.Term Var),
          toLocallyNameless (.abs x m) = .abs s →
            s ^ toLocallyNameless u = toLocallyNameless (m[x := u])) ∧
      (∀ m m' : Term Var, NamedBeta m m' ↔ toLocallyNameless m ⭢βᶠ toLocallyNameless m') ∧
      ∀ names : List Var, names.Nodup →
        (∀ m n : Term Var, (∀ x ∈ m.fv, x ∈ names) → (∀ x ∈ n.fv, x ∈ names) →
          (m =α n ↔ toDeBruijn names m = toDeBruijn names n)) ∧
        (∀ m : Term Var, (∀ x ∈ m.fv, x ∈ names) →
          DeBruijn.Untyped.LocallyNamelessBridge.scopedAt names.length (toDeBruijn names m)) ∧
        ∀ d : Tm, DeBruijn.Untyped.LocallyNamelessBridge.scopedAt names.length d →
          ∃ m : Term Var, (∀ x ∈ m.fv, x ∈ names) ∧ toDeBruijn names m = d :=
  ⟨fun _ _ => alphaEquiv_iff_toLocallyNameless_eq,
    ⟨toLocallyNameless_lc, fun _ => exists_toLocallyNameless_eq⟩,
    ⟨toLocallyNameless_subst, fun _ _ _ _ h => open_toLocallyNameless_abs h⟩,
    fun _ _ => namedBeta_iff_toLocallyNameless_beta,
    fun _ hnodup => ⟨fun _ _ hm hn => alphaEquiv_iff_toDeBruijn_eq hm hn,
      fun _ hm => scopedAt_toDeBruijn hm, fun _ hd => exists_toDeBruijn_eq hnodup hd⟩⟩

end Cslib.LambdaCalculus.Named.Untyped.Adequacy
