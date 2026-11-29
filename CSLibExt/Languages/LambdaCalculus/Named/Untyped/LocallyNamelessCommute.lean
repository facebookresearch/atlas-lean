/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.Named.Untyped.LocallyNamelessBridge
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta

/-!
# Substitution and β-reduction commute with the locally nameless translation

`toLocallyNameless` translates CSLib's named untyped λ-terms
(`Cslib.LambdaCalculus.Named.Untyped.Term`) into its locally nameless terms
(`Cslib.LambdaCalculus.LocallyNameless.Untyped.Term`) over the same type `Var` of names, and is a
bijection between the α-classes of named terms and the locally closed terms. This file shows that
the translation commutes with capture-avoiding substitution and with one-step β-reduction
(A. Charguéraud, *The locally nameless representation*, Journal of Automated Reasoning 49(3),
2012, Sections 2.1 and 3.5 to 3.7):

* `closeRec_subst_of_ne`: closing a name `y` commutes with substituting a term `s` for another
  name `x` when `y` is not free in `s`;
* `toLocallyNameless_subst`: the translation of `m[x := r]`, CSLib's capture-avoiding substitution
  of `r` for `x` in the named term `m`, is the locally nameless substitution of the translation of
  `r` for `x` in the translation of `m`;
* `NamedBeta`: one-step β-reduction of named terms, the compatible closure of the rule
  `(λx. m) n ⟶ m[x := n]` (H. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, 1984,
  Section 3.1), closed under α-equivalence on both sides;
* `toLocallyNameless_beta`: a named step translates to a step of CSLib's full β-reduction `⭢βᶠ`;
* `exists_namedBeta_of_toLocallyNameless_beta`: every full β-step of a translation is the
  translation of a named step;
* `namedBeta_iff_toLocallyNameless_beta`: the two together.

Every statement except `closeRec_subst_of_ne` assumes that every finite set of names misses some
name (`[HasFresh Var]`), as CSLib's named substitution does to rename a binder.
-/

public section

namespace Cslib.LambdaCalculus.Named.Untyped.LocallyNamelessBridge

open scoped LocallyNameless.Untyped.Term

universe u

/-- **Closing commutes with an unrelated substitution.** Let `x` and `y` be distinct names and
let `s` and `t` be locally nameless terms such that `y` is not free in `s`. Substituting `s` for
`x` in `t` and then closing `y` at index `k` gives the same term as closing `y` at index `k` in
`t` and then substituting `s` for `x`. -/
theorem closeRec_subst_of_ne {Var : Type u} [DecidableEq Var] {x y : Var} {k : ℕ}
    {s t : LocallyNameless.Untyped.Term Var} (hyx : y ≠ x) (hy : y ∉ s.fv) :
    (t[x := s])⟦k ↜ y⟧ = (t⟦k ↜ y⟧)[x := s] := by
  have hfresh : ∀ (u : LocallyNameless.Untyped.Term Var) (j : ℕ), y ∉ u.fv → u⟦j ↜ y⟧ = u := by
    intro u
    induction u <;> grind
  induction t generalizing k with
  | bvar i => rfl
  | fvar z =>
    by_cases hxz : x = z
    · subst hxz
      simp [LocallyNameless.Untyped.Term.subst_fvar, LocallyNameless.Untyped.Term.closeRec_fvar,
        hyx, hfresh s k hy]
    · by_cases hyz : y = z
      · subst hyz
        simp [LocallyNameless.Untyped.Term.subst_fvar, LocallyNameless.Untyped.Term.closeRec_fvar,
          hxz, LocallyNameless.Untyped.Term.subst_bvar]
      · simp [LocallyNameless.Untyped.Term.subst_fvar, LocallyNameless.Untyped.Term.closeRec_fvar,
          hxz, hyz]
  | app l r ihl ihr =>
    simp only [LocallyNameless.Untyped.Term.subst_app, LocallyNameless.Untyped.Term.closeRec_app,
      ihl, ihr]
  | abs t ih =>
    simp only [LocallyNameless.Untyped.Term.subst_abs, LocallyNameless.Untyped.Term.closeRec_abs,
      ih]

/-- **The translation commutes with substitution.** Assume that every finite set of names misses
some name. For named terms `m` and `r` and a name `x`, the translation of `m[x := r]`, CSLib's
capture-avoiding substitution of `r` for the free occurrences of `x` in `m`, is the locally
nameless substitution of the translation of `r` for `x` in the translation of `m`. -/
theorem toLocallyNameless_subst {Var : Type u} [DecidableEq Var] [HasFresh Var]
    (m r : Term Var) (x : Var) :
    toLocallyNameless (m[x := r]) = (toLocallyNameless m)[x := toLocallyNameless r] := by
  open LocallyNameless.Untyped.Term in
  induction m using Term.induction_by_sizeOf with
  | step m ih =>
    cases m with
    | var y =>
      by_cases h : y = x
      · subst h
        simp [toLocallyNameless, subst_fvar]
      · simp [toLocallyNameless, subst_fvar, h, Ne.symm h]
    | app m₁ m₂ =>
      have h₁ := ih m₁ (by simp only [Term.app.sizeOf_spec]; omega)
      have h₂ := ih m₂ (by simp only [Term.app.sizeOf_spec]; omega)
      rw [Term.subst_def] at h₁ h₂ ⊢
      simp only [Term.subst, toLocallyNameless, subst_app, h₁, h₂]
    | abs y m' =>
      by_cases hyx : y = x
      · subst hyx
        rw [Term.subst_def]
        simp only [Term.subst, ↓reduceIte, toLocallyNameless, subst_abs]
        rw [subst_fresh]
        simp [close_rec_fv]
      · by_cases hyr : y ∈ r.fv
        · rw [Term.subst_def]
          simp only [Term.subst, hyx, hyr, ↓reduceIte, not_true_eq_false, toLocallyNameless,
            subst_abs]
          have hz := HasFresh.fresh_notMem (m'.vars ∪ r.vars ∪ {x, y})
          set z := HasFresh.fresh (m'.vars ∪ r.vars ∪ {x, y})
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          obtain ⟨⟨hzm, hzr⟩, hzx, hzy⟩ := hz
          have hzrfv : z ∉ (toLocallyNameless r).fv := by
            rw [fv_toLocallyNameless]
            exact fun h => hzr (by rw [Term.vars_either_fv_or_bv]; exact Finset.mem_union_left _ h)
          have hzmfv : z ∉ (toLocallyNameless m').fv := by
            rw [fv_toLocallyNameless]
            exact fun h => hzm (by rw [Term.vars_either_fv_or_bv]; exact Finset.mem_union_left _ h)
          have hih := ih (m'.rename y z) (by
            rw [Term.rename_eq_sizeOf]; simp only [Term.abs.sizeOf_spec]; omega)
          rw [Term.subst_def] at hih
          rw [hih, toLocallyNameless_rename hzm, closeRec_subst_of_ne hzx hzrfv,
            closeRec_subst_fvar_self hzmfv]
        · rw [Term.subst_def]
          simp only [Term.subst, hyx, hyr, ↓reduceIte, not_false_eq_true, toLocallyNameless,
            subst_abs]
          have hih := ih m' (by simp only [Term.abs.sizeOf_spec]; omega)
          rw [Term.subst_def] at hih
          rw [hih, closeRec_subst_of_ne hyx (by rw [fv_toLocallyNameless]; exact hyr)]

/-- **One-step β-reduction of named terms.** Assume that every finite set of names misses some
name. `NamedBeta m n` holds when `n` is obtained from `m` by contracting one β-redex
`(λx. m₀) n₀` to `m₀[x := n₀]`, with CSLib's capture-avoiding substitution, anywhere in `m`, up
to α-equivalence of both sides: it is the compatible closure of the β-rule, closed under
α-equivalence. -/
inductive NamedBeta {Var : Type u} [DecidableEq Var] [HasFresh Var] :
    Term Var → Term Var → Prop
  /-- Contract a β-redex at the root. -/
  | beta (x : Var) (m n : Term Var) : NamedBeta (.app (.abs x m) n) (m[x := n])
  /-- Reduce the function of an application. -/
  | appL {m m' : Term Var} (n : Term Var) : NamedBeta m m' → NamedBeta (.app m n) (.app m' n)
  /-- Reduce the argument of an application. -/
  | appR (m : Term Var) {n n' : Term Var} : NamedBeta n n' → NamedBeta (.app m n) (.app m n')
  /-- Reduce under an abstraction. -/
  | abs (x : Var) {m m' : Term Var} : NamedBeta m m' → NamedBeta (.abs x m) (.abs x m')
  /-- Replace both sides by α-equivalent terms. -/
  | alpha {m m' n n' : Term Var} : m =α m' → n =α n' → NamedBeta m n → NamedBeta m' n'

/-- **The translation preserves one-step β-reduction.** Assume that every finite set of names
misses some name. If the named term `m` reduces to `m'` in one β-step, then the translation of
`m` reduces to the translation of `m'` in one step of full β-reduction. -/
theorem toLocallyNameless_beta {Var : Type u} [DecidableEq Var] [HasFresh Var]
    {m m' : Term Var} (h : NamedBeta m m') :
    toLocallyNameless m ⭢βᶠ toLocallyNameless m' := by
  open LocallyNameless.Untyped.Term in
  induction h with
  | beta x m n =>
    have habs := toLocallyNameless_lc (Term.abs x m)
    simp only [toLocallyNameless] at habs ⊢
    rw [toLocallyNameless_subst,
      ← close_open_to_subst _ _ _ (toLocallyNameless_lc m) (toLocallyNameless_lc n)]
    exact Xi.base (Beta.beta habs (toLocallyNameless_lc n))
  | appL n _ ih => exact Xi.appR (toLocallyNameless_lc n) ih
  | appR m _ ih => exact Xi.appL (toLocallyNameless_lc m) ih
  | abs x _ ih => exact FullBeta.step_abs_close ih
  | alpha hm hn _ ih =>
    rwa [← toLocallyNameless_eq_of_alphaEquiv hm, ← toLocallyNameless_eq_of_alphaEquiv hn]

/-- **The translation reflects one-step β-reduction.** Assume that every finite set of names
misses some name. If the translation of the named term `m` reduces to a locally nameless term `M'`
in one step of full β-reduction, then `m` reduces in one β-step to a named term whose translation
is `M'`. -/
theorem exists_namedBeta_of_toLocallyNameless_beta {Var : Type u} [DecidableEq Var]
    [HasFresh Var] {m : Term Var} {M' : LocallyNameless.Untyped.Term Var}
    (h : toLocallyNameless m ⭢βᶠ M') :
    ∃ m', NamedBeta m m' ∧ toLocallyNameless m' = M' := by
  open LocallyNameless.Untyped.Term in
  suffices H : ∀ {T U : LocallyNameless.Untyped.Term Var}, T ⭢βᶠ U →
      ∀ m : Term Var, toLocallyNameless m = T → ∃ m', NamedBeta m m' ∧ toLocallyNameless m' = U
    from H h m rfl
  intro T U hT
  induction hT with
  | base hb =>
    intro m hm
    cases hb with
    | beta _ _ =>
      cases m with
      | var => simp [toLocallyNameless] at hm
      | abs => simp [toLocallyNameless] at hm
      | app m₁ m₂ =>
        simp only [toLocallyNameless, app.injEq] at hm
        obtain ⟨h₁, rfl⟩ := hm
        cases m₁ with
        | var => simp [toLocallyNameless] at h₁
        | app => simp [toLocallyNameless] at h₁
        | abs y m₀ =>
          simp only [toLocallyNameless, abs.injEq] at h₁
          subst h₁
          refine ⟨m₀[y := m₂], NamedBeta.beta y m₀ m₂, ?_⟩
          rw [toLocallyNameless_subst,
            ← close_open_to_subst _ _ _ (toLocallyNameless_lc m₀) (toLocallyNameless_lc m₂)]
          rfl
  | appL _ _ ih =>
    intro m hm
    cases m with
    | var => simp [toLocallyNameless] at hm
    | abs => simp [toLocallyNameless] at hm
    | app m₁ m₂ =>
      simp only [toLocallyNameless, app.injEq] at hm
      obtain ⟨rfl, h₂⟩ := hm
      obtain ⟨m₂', hstep, heq⟩ := ih m₂ h₂
      exact ⟨.app m₁ m₂', NamedBeta.appR m₁ hstep, by simp only [toLocallyNameless, heq]⟩
  | appR _ _ ih =>
    intro m hm
    cases m with
    | var => simp [toLocallyNameless] at hm
    | abs => simp [toLocallyNameless] at hm
    | app m₁ m₂ =>
      simp only [toLocallyNameless, app.injEq] at hm
      obtain ⟨h₁, rfl⟩ := hm
      obtain ⟨m₁', hstep, heq⟩ := ih m₁ h₁
      exact ⟨.app m₁' m₂, NamedBeta.appL m₂ hstep, by simp only [toLocallyNameless, heq]⟩
  | @abs M N xs _ ih =>
    intro m hm
    cases m with
    | var => simp [toLocallyNameless] at hm
    | app => simp [toLocallyNameless] at hm
    | abs y m₀ =>
      simp only [toLocallyNameless, abs.injEq] at hm
      subst hm
      have hz := HasFresh.fresh_notMem (xs ∪ m₀.vars ∪ N.fv)
      set z := HasFresh.fresh (xs ∪ m₀.vars ∪ N.fv)
      simp only [Finset.mem_union, not_or] at hz
      obtain ⟨⟨hzxs, hzm⟩, hzN⟩ := hz
      have hzfv : z ∉ (toLocallyNameless m₀).fv := by
        rw [fv_toLocallyNameless]
        exact fun h => hzm (by rw [Term.vars_either_fv_or_bv]; exact Finset.mem_union_left _ h)
      have hT : toLocallyNameless (m₀.rename y z) =
          ((toLocallyNameless m₀)⟦0 ↜ y⟧) ^ fvar z := by
        rw [toLocallyNameless_rename hzm]
        exact (close_openRec_to_subst _ _ _ _ (toLocallyNameless_lc m₀) (.fvar z)).symm
      obtain ⟨m₁, hstep, heq⟩ := ih z hzxs (m₀.rename y z) hT
      have halpha := alphaEquiv_of_toLocallyNameless_eq (m := Term.abs z (m₀.rename y z))
        (n := Term.abs y m₀) (by
          simp only [toLocallyNameless]
          rw [toLocallyNameless_rename hzm, closeRec_subst_fvar_self hzfv])
      refine ⟨.abs z m₁, NamedBeta.alpha halpha (Term.AlphaEquiv.refl _) (NamedBeta.abs z hstep),
        ?_⟩
      simp only [toLocallyNameless, heq]
      exact congrArg LocallyNameless.Untyped.Term.abs (open_close z N 0 hzN).symm

/-- **The translation commutes with one-step β-reduction.** Assume that every finite set of names
misses some name. A named term `m` reduces to a named term `m'` in one β-step if and only if the
translation of `m` reduces to the translation of `m'` in one step of full β-reduction. -/
theorem namedBeta_iff_toLocallyNameless_beta {Var : Type u} [DecidableEq Var] [HasFresh Var]
    {m m' : Term Var} :
    NamedBeta m m' ↔ toLocallyNameless m ⭢βᶠ toLocallyNameless m' := by
  constructor
  · exact toLocallyNameless_beta
  · intro h
    obtain ⟨m'', hstep, heq⟩ := exists_namedBeta_of_toLocallyNameless_beta h
    exact NamedBeta.alpha (Term.AlphaEquiv.refl m) (alphaEquiv_of_toLocallyNameless_eq heq) hstep

end Cslib.LambdaCalculus.Named.Untyped.LocallyNamelessBridge
