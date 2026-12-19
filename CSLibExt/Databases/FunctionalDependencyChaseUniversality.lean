/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencyChase

/-!
# Universality of the chase for functional dependencies

Let `g` be a map of terms that sends every row of a finite atom set `I` to a row of a set of
atoms `T` satisfying the dependencies. Each non-failing chase step replaces a variable `x` by a
term `t` taken from two rows that agree on the left side of a dependency; their images agree
there too, so the dependency in `T` gives `g x = g t`, and `g` is unchanged by the replacement.
By induction along a successful chase sequence, `g` still sends every row of the final atom set
into `T` and agrees with itself composed with the chase homomorphism.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 10.11 (p. 74).
-/

@[expose] public section

namespace Cslib.Databases.FDChase

variable {S : RelationalSchema} {C V : Type*} [LinearOrder V]
  {deps : (R : S.Name) → Set (FD (S.Attr R))}

/-- A map that identifies the two entries at a disagreeing position identifies the replaced
variable with its replacement. -/
private theorem map_eq_of_replacementOf {g : C ⊕ V → C ⊕ V} {a b : C ⊕ V}
    {p : V × (C ⊕ V)} (hp : replacementOf a b = some p) (hab : g a = g b) :
    g (.inr p.1) = g p.2 := by
  cases a with
  | inl c =>
    cases b with
    | inl c' => simp [replacementOf_inl_inl] at hp
    | inr x =>
      rw [replacementOf_inl_inr] at hp
      obtain rfl := Option.some.inj hp
      exact hab.symm
  | inr x =>
    cases b with
    | inl c =>
      rw [replacementOf_inr_inl] at hp
      obtain rfl := Option.some.inj hp
      exact hab
    | inr y =>
      rw [replacementOf_inr_inr] at hp
      obtain rfl := Option.some.inj hp
      rcases le_total x y with h | h
      · simp only [max_eq_right h, min_eq_left h]
        exact hab.symm
      · simp only [max_eq_left h, min_eq_right h]
        exact hab

/-- Along a finite run, a map sending the rows of the start into a set of atoms satisfying
the dependencies sends the rows of the final atom set there too, and is unchanged by composing
with the replacements of the run. -/
private theorem run_map {I : AtomSet S C V} {ps : List (V × (C ⊕ V))}
    {outcome : Option (AtomSet S C V)} (hrun : Run deps I ps outcome)
    (T : (R : S.Name) → Set (S.Attr R → C ⊕ V)) (hT : ∀ R, ∀ f ∈ deps R, f.HoldsIn (T R))
    (g : C ⊕ V → C ⊕ V) :
    (∀ R, ∀ u ∈ I.val R, g ∘ u ∈ T R) →
      (∀ J, outcome = some J → ∀ R, ∀ u ∈ J.val R, g ∘ u ∈ T R) ∧
        g ∘ ps.foldr (fun p h => h ∘ replace p) id = g := by
  induction hrun with
  | nil I =>
    intro hg
    refine ⟨fun J hJ => ?_, rfl⟩
    cases hJ
    exact hg
  | fail _ =>
    intro _
    exact ⟨fun J hJ => (nomatch hJ), rfl⟩
  | @next I p ps outcome hstep _ ih =>
    intro hg
    obtain ⟨R, f, hf, i, hi, u, hu, v, hv, hagree, -, hp⟩ := hstep
    have hgi : g (u i) = g (v i) :=
      hT R f hf (g ∘ u) (hg R u hu) (g ∘ v) (hg R v hv)
        (fun j hj => congrArg g (hagree j hj)) i hi
    have hx : g (.inr p.1) = g p.2 := map_eq_of_replacementOf hp.symm hgi
    have hrep : g ∘ replace p = g := by
      funext z
      cases z with
      | inl c => rfl
      | inr z =>
        change g (replace p (.inr z)) = g (.inr z)
        rw [replace_inr]
        split_ifs with h
        · subst h
          exact hx.symm
        · rfl
    have hg' : ∀ R, ∀ w ∈ (mapTerms (replace p) I).val R, g ∘ w ∈ T R := by
      rintro R _ ⟨w, hw, rfl⟩
      change (g ∘ replace p) ∘ w ∈ T R
      rw [hrep]
      exact hg R w hw
    obtain ⟨h1, h2⟩ := ih hg'
    refine ⟨h1, ?_⟩
    change g ∘ (ps.foldr (fun p h => h ∘ replace p) id ∘ replace p) = g
    rw [← Function.comp_assoc, h2, hrep]

/-- **Universality of the chase for functional dependencies.** Let `I` be a finite atom set,
`deps` a set of functional dependencies on its schema, `s` a successful chase sequence of `I`
by `deps` with final atom set `J` and chase homomorphism `h`, and `T` a set of atoms that
satisfies every dependency of `deps`, with variables read as values. If a map of terms `g` sends
every row of `I` to a row of `T` and a tuple `a` to `b`, then `g` sends every row of `J` to a
row of `T` and the tuple `h ∘ a` to `b`: the pair `(J, h ∘ a)` maps to `(T, b)`. The map need not
fix constants; a homomorphism, which does, is a special case.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 10.11 (p. 74). -/
theorem Sequence.universal {I : AtomSet S C V} (s : Sequence deps I) {J : AtomSet S C V}
    (hJ : s.outcome = some J) (T : (R : S.Name) → Set (S.Attr R → C ⊕ V))
    (hT : ∀ R, ∀ f ∈ deps R, f.HoldsIn (T R)) (g : C ⊕ V → C ⊕ V)
    (hg : ∀ R, ∀ u ∈ I.val R, g ∘ u ∈ T R) {ι : Type*} (a b : ι → C ⊕ V)
    (hab : g ∘ a = b) :
    (∀ R, ∀ u ∈ J.val R, g ∘ u ∈ T R) ∧ g ∘ (s.hom hJ ∘ a) = b := by
  obtain ⟨h1, h2⟩ := run_map s.run T hT g hg
  refine ⟨h1 J hJ, ?_⟩
  change (g ∘ s.replacements.foldr (fun p h => h ∘ replace p) id) ∘ a = b
  rw [h2, hab]

end Cslib.Databases.FDChase
