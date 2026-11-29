/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.IsoRecursive
public import CSLibExt.Languages.TypeSafety

/-!
# Iso-recursive types: preservation and safety

Type safety for the call-by-value lambda calculus with products, sums and iso-recursive types of
`IsoRecursive`, after Harper, *Practical Foundations for Programming Languages* (2nd ed.,
Cambridge University Press, 2016), Theorem 20.1: reduction preserves types in every context
(`preservation`), and with `progress`, every term that a closed well-typed term reduces to is a
value or takes a step (`safety`). Safety is obtained from the type-safety schema
`Cslib.Languages.TypeSafety.final_or_step_of_reflTransGen`.

Since `fold`, `unfold` and `lam` are unannotated, the type of a term is not determined by its
syntax. The inversion lemmas therefore keep the type of the term as a variable and return an
equation for it.

## Main results

- the inversion lemmas `HasType.unit_inv` to `HasType.case_inv`, and canonical forms of values of
  function, recursive, product and sum types;
- `Value.not_step`: values do not step; `Step.deterministic`: reduction is deterministic;
- `HasType.shift` (weakening), `HasType.substAt` and `HasType.subst` (substitution);
- `preservation`, `preservation_steps`, `safety` and `not_stuck`.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.IsoRecursive

/-! ### Inversion -/

namespace HasType

/-- If `unit` has type `T` in a context, then `T` is `unit`. -/
theorem unit_inv {Γ : List Ty} {T : Ty} (h : HasType Γ .unit T) : T = .unit := by
  cases h
  rfl

/-- If `var n` has type `T` in `Γ`, then `T` is the entry of `Γ` at index `n`. -/
theorem var_inv {Γ : List Ty} {n : ℕ} {T : Ty} (h : HasType Γ (.var n) T) : Γ[n]? = some T := by
  cases h with
  | var hn => exact hn

/-- If `lam t` has type `T` in `Γ`, then `T` is a function type `a → b` and `t` has type `b` in
`a :: Γ`. -/
theorem lam_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.lam t) T) :
    ∃ a b, T = .arr a b ∧ HasType (a :: Γ) t b := by
  cases h with
  | lam ht => exact ⟨_, _, rfl, ht⟩

/-- If `app t u` has type `T` in `Γ`, then for some type `a`, `t` has type `a → T` and `u` has
type `a`. -/
theorem app_inv {Γ : List Ty} {t u : Tm} {T : Ty} (h : HasType Γ (.app t u) T) :
    ∃ a, HasType Γ t (.arr a T) ∧ HasType Γ u a := by
  cases h with
  | app hf hu => exact ⟨_, hf, hu⟩

/-- If `fold t` has type `T` in `Γ`, then `T` is a recursive type `μX. a` and `t` has its
unfolding `[X ↦ μX. a] a`. -/
theorem fold_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.fold t) T) :
    ∃ a, T = .mu a ∧ HasType Γ t a.unfold := by
  cases h with
  | fold ht => exact ⟨_, rfl, ht⟩

/-- If `unfold t` has type `T` in `Γ`, then for some recursive type `μX. a` that `t` has, `T` is
its unfolding `[X ↦ μX. a] a`. -/
theorem unfold_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.unfold t) T) :
    ∃ a, T = a.unfold ∧ HasType Γ t (.mu a) := by
  cases h with
  | unfold ht => exact ⟨_, rfl, ht⟩

/-- If `pair t u` has type `T` in `Γ`, then `T` is a product `a × b` with `t` of type `a` and `u`
of type `b`. -/
theorem pair_inv {Γ : List Ty} {t u : Tm} {T : Ty} (h : HasType Γ (.pair t u) T) :
    ∃ a b, T = .prod a b ∧ HasType Γ t a ∧ HasType Γ u b := by
  cases h with
  | pair ht hu => exact ⟨_, _, rfl, ht, hu⟩

/-- If `fst t` has type `T` in `Γ`, then `t` has a product type `T × b` for some `b`. -/
theorem fst_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.fst t) T) :
    ∃ b, HasType Γ t (.prod T b) := by
  cases h with
  | fst ht => exact ⟨_, ht⟩

/-- If `snd t` has type `T` in `Γ`, then `t` has a product type `a × T` for some `a`. -/
theorem snd_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.snd t) T) :
    ∃ a, HasType Γ t (.prod a T) := by
  cases h with
  | snd ht => exact ⟨_, ht⟩

/-- If `inl t` has type `T` in `Γ`, then `T` is a sum `a + b` and `t` has type `a`. -/
theorem inl_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.inl t) T) :
    ∃ a b, T = .sum a b ∧ HasType Γ t a := by
  cases h with
  | inl ht => exact ⟨_, _, rfl, ht⟩

/-- If `inr t` has type `T` in `Γ`, then `T` is a sum `a + b` and `t` has type `b`. -/
theorem inr_inv {Γ : List Ty} {t : Tm} {T : Ty} (h : HasType Γ (.inr t) T) :
    ∃ a b, T = .sum a b ∧ HasType Γ t b := by
  cases h with
  | inr ht => exact ⟨_, _, rfl, ht⟩

/-- If `case t f g` has type `T` in `Γ`, then for some types `a` and `b`, `t` has type `a + b`,
`f` has type `a → T` and `g` has type `b → T`. -/
theorem case_inv {Γ : List Ty} {t f g : Tm} {T : Ty} (h : HasType Γ (.case t f g) T) :
    ∃ a b, HasType Γ t (.sum a b) ∧ HasType Γ f (.arr a T) ∧ HasType Γ g (.arr b T) := by
  cases h with
  | case ht hf hg => exact ⟨_, _, ht, hf, hg⟩

end HasType

/-! ### Values -/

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

/-- Values do not step: if `t` is a value, there is no `t'` with `Step t t'`. -/
theorem not_step {t t' : Tm} (hv : Value t) : ¬ Step t t' := by
  induction hv generalizing t' with
  | unit => intro hs; cases hs
  | lam _ => intro hs; cases hs
  | fold _ ih =>
      intro hs
      cases hs with
      | foldL h => exact ih h
  | pair _ _ ih₁ ih₂ =>
      intro hs
      cases hs with
      | pairL h => exact ih₁ h
      | pairR _ h => exact ih₂ h
  | inl _ ih =>
      intro hs
      cases hs with
      | inlL h => exact ih h
  | inr _ ih =>
      intro hs
      cases hs with
      | inrL h => exact ih h

end Value

/-- Reduction is deterministic: if `t` steps to `t₁` and to `t₂`, then `t₁ = t₂`. -/
theorem Step.deterministic {t t₁ t₂ : Tm} (h₁ : Step t t₁) (h₂ : Step t t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | appL h ih =>
      cases h₂ with
      | appL h' => rw [ih h']
      | appR hv _ => exact absurd h (Value.not_step hv)
      | beta _ => exact absurd h (Value.not_step (Value.lam _))
  | appR hv h ih =>
      cases h₂ with
      | appL h' => exact absurd h' (Value.not_step hv)
      | appR _ h' => rw [ih h']
      | beta hu => exact absurd h (Value.not_step hu)
  | beta hu =>
      cases h₂ with
      | appL h' => exact absurd h' (Value.not_step (Value.lam _))
      | appR _ h' => exact absurd h' (Value.not_step hu)
      | beta _ => rfl
  | unfoldL h ih =>
      cases h₂ with
      | unfoldL h' => rw [ih h']
      | unfoldFold hv => exact absurd h (Value.not_step (Value.fold hv))
  | foldL _ ih =>
      cases h₂ with
      | foldL h' => rw [ih h']
  | unfoldFold hv =>
      cases h₂ with
      | unfoldL h' => exact absurd h' (Value.not_step (Value.fold hv))
      | unfoldFold _ => rfl
  | pairL h ih =>
      cases h₂ with
      | pairL h' => rw [ih h']
      | pairR hv _ => exact absurd h (Value.not_step hv)
  | pairR hv _ ih =>
      cases h₂ with
      | pairL h' => exact absurd h' (Value.not_step hv)
      | pairR _ h' => rw [ih h']
  | fstL h ih =>
      cases h₂ with
      | fstL h' => rw [ih h']
      | fstPair hv hw => exact absurd h (Value.not_step (Value.pair hv hw))
  | sndL h ih =>
      cases h₂ with
      | sndL h' => rw [ih h']
      | sndPair hv hw => exact absurd h (Value.not_step (Value.pair hv hw))
  | inlL _ ih =>
      cases h₂ with
      | inlL h' => rw [ih h']
  | inrL _ ih =>
      cases h₂ with
      | inrL h' => rw [ih h']
  | caseL h ih =>
      cases h₂ with
      | caseL h' => rw [ih h']
      | caseInl hv => exact absurd h (Value.not_step (Value.inl hv))
      | caseInr hv => exact absurd h (Value.not_step (Value.inr hv))
  | fstPair hv hw =>
      cases h₂ with
      | fstL h' => exact absurd h' (Value.not_step (Value.pair hv hw))
      | fstPair _ _ => rfl
  | sndPair hv hw =>
      cases h₂ with
      | sndL h' => exact absurd h' (Value.not_step (Value.pair hv hw))
      | sndPair _ _ => rfl
  | caseInl hv =>
      cases h₂ with
      | caseL h' => exact absurd h' (Value.not_step (Value.inl hv))
      | caseInl _ => rfl
  | caseInr hv =>
      cases h₂ with
      | caseL h' => exact absurd h' (Value.not_step (Value.inr hv))
      | caseInr _ => rfl

/-! ### Weakening and substitution -/

/-- Weakening: if `t` has type `a` in `Γ`, then `t.shift 1 c` has type `a` in the context
`Γ.insertIdx c b` obtained by inserting any type `b` at a position `c ≤ Γ.length`. -/
theorem HasType.shift {Γ : List Ty} {t : Tm} {a : Ty} (h : HasType Γ t a) {c : ℕ} {b : Ty}
    (hc : c ≤ Γ.length) : HasType (Γ.insertIdx c b) (t.shift 1 c) a := by
  induction h generalizing c with
  | unit => exact HasType.unit
  | @var Γ n a hn =>
      by_cases hnc : n < c
      · simp only [Tm.shift, ite_eq_left hnc]
        exact HasType.var ((List.getElem?_insertIdx_of_lt hnc).trans hn)
      · simp only [Tm.shift, ite_eq_right hnc]
        have h₁ : ¬ n + 1 < c := by omega
        have h₂ : n + 1 ≠ c := by omega
        refine HasType.var ?_
        rw [List.getElem?_insertIdx, ite_eq_right h₁, ite_eq_right h₂, Nat.add_sub_cancel]
        exact hn
  | lam _ ih =>
      simp only [Tm.shift]
      refine HasType.lam ?_
      have h := ih (c := c + 1) (by simpa using hc)
      rwa [List.insertIdx_succ_cons] at h
  | app _ _ ihf ihu => exact HasType.app (ihf hc) (ihu hc)
  | fold _ ih => exact HasType.fold (ih hc)
  | unfold _ ih => exact HasType.unfold (ih hc)
  | pair _ _ iht ihu => exact HasType.pair (iht hc) (ihu hc)
  | fst _ ih => exact HasType.fst (ih hc)
  | snd _ ih => exact HasType.snd (ih hc)
  | inl _ ih => exact HasType.inl (ih hc)
  | inr _ ih => exact HasType.inr (ih hc)
  | case _ _ _ iht ihf ihg => exact HasType.case (iht hc) (ihf hc) (ihg hc)

/-- Substitution: if `t` has type `a` in the context `Γ.insertIdx j b`, with `b` inserted at a
position `j ≤ Γ.length`, and `u` has type `b` in `Γ`, then `t.substAt j u` has type `a` in
`Γ`. -/
theorem HasType.substAt {Γ : List Ty} {t u : Tm} {a b : Ty} {j : ℕ}
    (ht : HasType (Γ.insertIdx j b) t a) (hu : HasType Γ u b) (hj : j ≤ Γ.length) :
    HasType Γ (t.substAt j u) a := by
  generalize hΔ : Γ.insertIdx j b = Δ at ht
  induction ht generalizing Γ j u with
  | unit => exact HasType.unit
  | @var Δ n a' hn =>
      subst hΔ
      simp only [Tm.substAt]
      rcases Nat.lt_trichotomy n j with hnj | rfl | hnj
      · rw [ite_eq_left hnj]
        exact HasType.var ((List.getElem?_insertIdx_of_lt hnj).symm.trans hn)
      · rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        rw [List.getElem?_insertIdx_self, ite_eq_left hj] at hn
        cases hn
        exact hu
      · have h₁ : ¬ n < j := by omega
        have h₂ : n ≠ j := by omega
        rw [ite_eq_right h₁, ite_eq_right h₂]
        rw [List.getElem?_insertIdx, ite_eq_right h₁, ite_eq_right h₂] at hn
        exact HasType.var hn
  | @lam Δ t a' b' _ ih =>
      simp only [Tm.substAt]
      refine HasType.lam (ih ?_ ?_ ?_)
      · simpa using HasType.shift hu (c := 0) (b := a') (Nat.zero_le _)
      · simpa using hj
      · rw [List.insertIdx_succ_cons, hΔ]
  | app _ _ ihf ihu => exact HasType.app (ihf ‹_› ‹_› ‹_›) (ihu ‹_› ‹_› ‹_›)
  | fold _ ih => exact HasType.fold (ih ‹_› ‹_› ‹_›)
  | unfold _ ih => exact HasType.unfold (ih ‹_› ‹_› ‹_›)
  | pair _ _ iht ihu => exact HasType.pair (iht ‹_› ‹_› ‹_›) (ihu ‹_› ‹_› ‹_›)
  | fst _ ih => exact HasType.fst (ih ‹_› ‹_› ‹_›)
  | snd _ ih => exact HasType.snd (ih ‹_› ‹_› ‹_›)
  | inl _ ih => exact HasType.inl (ih ‹_› ‹_› ‹_›)
  | inr _ ih => exact HasType.inr (ih ‹_› ‹_› ‹_›)
  | case _ _ _ iht ihf ihg =>
      exact HasType.case (iht ‹_› ‹_› ‹_›) (ihf ‹_› ‹_› ‹_›) (ihg ‹_› ‹_› ‹_›)

/-- Substitution for variable `0`: if `t` has type `a` in `b :: Γ` and `u` has type `b` in `Γ`,
then `t.subst u` has type `a` in `Γ`. -/
theorem HasType.subst {Γ : List Ty} {t u : Tm} {a b : Ty} (ht : HasType (b :: Γ) t a)
    (hu : HasType Γ u b) : HasType Γ (t.subst u) a := by
  exact HasType.substAt (j := 0) (by simpa using ht) hu (Nat.zero_le _)

/-! ### Safety -/

/-- Preservation (Harper, Theorem 20.1, part 1): if `t` has type `a` in a context `Γ` and `t`
steps to `t'`, then `t'` has type `a` in `Γ`. -/
theorem preservation {Γ : List Ty} {t t' : Tm} {a : Ty} (h : HasType Γ t a) (hs : Step t t') :
    HasType Γ t' a := by
  induction hs generalizing a with
  | appL _ ih =>
      obtain ⟨_, hf, hu⟩ := HasType.app_inv h
      exact HasType.app (ih hf) hu
  | appR _ _ ih =>
      obtain ⟨_, hf, hu⟩ := HasType.app_inv h
      exact HasType.app hf (ih hu)
  | beta _ =>
      obtain ⟨_, hf, hu⟩ := HasType.app_inv h
      obtain ⟨_, _, he, hb⟩ := HasType.lam_inv hf
      obtain ⟨rfl, rfl⟩ := Ty.arr.inj he
      exact HasType.subst hb hu
  | unfoldL _ ih =>
      obtain ⟨_, rfl, ht⟩ := HasType.unfold_inv h
      exact HasType.unfold (ih ht)
  | foldL _ ih =>
      obtain ⟨_, rfl, ht⟩ := HasType.fold_inv h
      exact HasType.fold (ih ht)
  | unfoldFold _ =>
      obtain ⟨_, rfl, ht⟩ := HasType.unfold_inv h
      obtain ⟨_, he, ht'⟩ := HasType.fold_inv ht
      obtain rfl := Ty.mu.inj he
      exact ht'
  | pairL _ ih =>
      obtain ⟨_, _, rfl, ht, hu⟩ := HasType.pair_inv h
      exact HasType.pair (ih ht) hu
  | pairR _ _ ih =>
      obtain ⟨_, _, rfl, ht, hu⟩ := HasType.pair_inv h
      exact HasType.pair ht (ih hu)
  | fstL _ ih =>
      obtain ⟨_, ht⟩ := HasType.fst_inv h
      exact HasType.fst (ih ht)
  | sndL _ ih =>
      obtain ⟨_, ht⟩ := HasType.snd_inv h
      exact HasType.snd (ih ht)
  | inlL _ ih =>
      obtain ⟨_, _, rfl, ht⟩ := HasType.inl_inv h
      exact HasType.inl (ih ht)
  | inrL _ ih =>
      obtain ⟨_, _, rfl, ht⟩ := HasType.inr_inv h
      exact HasType.inr (ih ht)
  | caseL _ ih =>
      obtain ⟨_, _, ht, hf, hg⟩ := HasType.case_inv h
      exact HasType.case (ih ht) hf hg
  | fstPair _ _ =>
      obtain ⟨_, ht⟩ := HasType.fst_inv h
      obtain ⟨_, _, he, hv, -⟩ := HasType.pair_inv ht
      obtain ⟨rfl, -⟩ := Ty.prod.inj he
      exact hv
  | sndPair _ _ =>
      obtain ⟨_, ht⟩ := HasType.snd_inv h
      obtain ⟨_, _, he, -, hw⟩ := HasType.pair_inv ht
      obtain ⟨-, rfl⟩ := Ty.prod.inj he
      exact hw
  | caseInl _ =>
      obtain ⟨_, _, ht, hf, -⟩ := HasType.case_inv h
      obtain ⟨_, _, he, hv⟩ := HasType.inl_inv ht
      obtain ⟨rfl, -⟩ := Ty.sum.inj he
      exact HasType.app hf hv
  | caseInr _ =>
      obtain ⟨_, _, ht, -, hg⟩ := HasType.case_inv h
      obtain ⟨_, _, he, hv⟩ := HasType.inr_inv ht
      obtain ⟨-, rfl⟩ := Ty.sum.inj he
      exact HasType.app hg hv

/-- Preservation along reduction sequences: if `t` has type `a` in `Γ` and `t` reduces to `t'` in
finitely many steps, then `t'` has type `a` in `Γ`. -/
theorem preservation_steps {Γ : List Ty} {t t' : Tm} {a : Ty} (h : HasType Γ t a)
    (hs : Relation.ReflTransGen Step t t') : HasType Γ t' a := by
  induction hs with
  | refl => exact h
  | tail _ hst ih => exact preservation ih hst

/-- Safety: if a closed term `t` has a type and reduces to `t'` in finitely many steps, then `t'`
is a value or takes a step. -/
theorem safety {t t' : Tm} {a : Ty} (h : HasType [] t a) (hs : Relation.ReflTransGen Step t t') :
    Value t' ∨ ∃ t'', Step t' t'' := by
  refine Cslib.Languages.TypeSafety.final_or_step_of_reflTransGen Step Value
    (fun t a => HasType [] t a) progress ?_ h hs
  intro _ _ _ hst ht
  exact preservation ht hst

/-- A closed term that has a type never reduces to a stuck term, one that is not a value and
takes no step. -/
theorem not_stuck {t t' : Tm} {a : Ty} (h : HasType [] t a)
    (hs : Relation.ReflTransGen Step t t') : ¬ (¬ Value t' ∧ Relation.Normal Step t') := by
  refine Cslib.Languages.TypeSafety.not_stuck_of_reflTransGen Step Value
    (fun t a => HasType [] t a) progress ?_ h hs
  intro _ _ _ hst ht
  exact preservation ht hst

end Cslib.Languages.LambdaCalculus.IsoRecursive
