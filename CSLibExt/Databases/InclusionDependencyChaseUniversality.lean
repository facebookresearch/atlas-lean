/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.InclusionDependencyChase

/-!
# Universality of the chase for inclusion dependencies

Let `T` be a possibly infinite instance satisfying a set of inclusion dependencies and `g` a map
of terms that sends every row of a finite atom set `I` to a row of `T`. Extend `g` to the fresh
variables of the chase by recursion on terms: the fresh variable for `σ`, a position `ℓ` and a
projected tuple goes to the entry at `ℓ` of a chosen row of `T` that matches the image of the
projected tuple, when there is one. Each chase step adds `new(σ, ū)` for an atom `R(ū)` already
mapped into `T`; since `T` satisfies `σ`, a matching row exists, and the extension sends
`new(σ, ū)` to it. So the extension maps the result of every finite or infinite chase sequence
into `T`.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 11.8 (p. 81).
-/

@[expose] public section

namespace Cslib.Databases.INDChase

variable {S : RelationalSchema} {C V W : Type*}

/-- The extension of a map of input terms to all chase terms: a fresh variable goes to the entry
at its position of a chosen row of `T` that matches the image of its projected tuple, and to an
arbitrary value when there is no such row. -/
private noncomputable def extend [Nonempty W] (T : S.Instance W) (g : C ⊕ V → W) :
    Term S C V → W
  | .input t => g t
  | .fresh σ ℓ u => by
    classical
    exact if h : ∃ s ∈ T σ.target, ∀ k, s (σ.rhs k) = extend T g (u k) then h.choose ℓ
      else Classical.arbitrary W

/-- If `T` satisfies `σ` and the extension maps `R(ū)` into `T`, it maps `new(σ, ū)` into `T`. -/
private theorem extend_newAtom [Nonempty W] {T : S.Instance W} {g : C ⊕ V → W} {σ : IND S}
    (hσ : σ.HoldsIn T) {ū : S.Attr σ.source → Term S C V}
    (hū : extend T g ∘ ū ∈ T σ.source) :
    extend T g ∘ (newAtom σ ū).2 ∈ T (newAtom σ ū).1 := by
  classical
  obtain ⟨s, hs, hsu⟩ := (σ.holdsIn_iff_exists_row T).1 hσ _ hū
  have hex : ∃ s ∈ T σ.target, ∀ k, s (σ.rhs k) = extend T g ((ū ∘ σ.lhs) k) :=
    ⟨s, hs, fun k => (hsu k).symm⟩
  have heq : extend T g ∘ (newAtom σ ū).2 = hex.choose := by
    funext ℓ
    by_cases hℓ : ∃ k, σ.rhs k = ℓ
    · obtain ⟨k, rfl⟩ := hℓ
      change extend T g ((newAtom σ ū).2 (σ.rhs k)) = _
      rw [newAtom_snd_rhs]
      exact (hex.choose_spec.2 k).symm
    · push Not at hℓ
      change extend T g ((newAtom σ ū).2 ℓ) = _
      rw [newAtom_snd_of_not_mem σ ū hℓ]
      change (if h : _ then _ else _) = _
      simp only [hex, ↓reduceDIte]
  rw [heq]
  exact hex.choose_spec.1

/-- Along the steps of a chase sequence, the extension maps every set of the sequence into `T`. -/
private theorem extend_sets [Nonempty W] {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    {T : S.Instance W} (hT : ∀ σ ∈ deps, σ.HoldsIn T) {g : C ⊕ V → W}
    (hg : ∀ R, ∀ t ∈ I.val R, g ∘ t ∈ T R) {sets : ℕ → Set (Atom S (Term S C V))}
    (h0 : sets 0 = atomsOf I) {n : ℕ} (hstep : ∀ i < n, Step deps (sets i) (sets (i + 1))) :
    ∀ i ≤ n, ∀ A ∈ sets i, extend T g ∘ A.2 ∈ T A.1 := by
  intro i
  induction i with
  | zero =>
    intro _ A hA
    rw [h0] at hA
    obtain ⟨t, ht, he⟩ := hA
    rw [he]
    exact hg A.1 t ht
  | succ i ih =>
    intro hi A hA
    obtain ⟨σ, hσ, ū, ⟨hmem, -⟩, heq⟩ := hstep i hi
    rw [heq] at hA
    rcases hA with rfl | hA
    · exact extend_newAtom (hT σ hσ) (ih (Nat.le_of_succ_le hi) _ hmem)
    · exact ih (Nat.le_of_succ_le hi) A hA

/-- **Universality of the chase for inclusion dependencies.** Let `I` be a finite atom set,
`deps` a set of inclusion dependencies and `T` a possibly infinite instance, with values in a
nonempty type, that satisfies every dependency of `deps`. If a map `g` of input terms sends every
row of `I` to a row of `T`, then `g` extends to a map `G` of all chase terms that sends every
atom of the result of every finite chase sequence and of every infinite chase sequence of `I`
under `deps` to a row of `T`. Since `G` agrees with `g` on input terms, a map of `(I, ū)` to
`(T, v̄)` gives a map of `(Chase(I, deps), ū)` to `(T, v̄)`; a homomorphism, which also fixes
constants, is a special case.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying
Data*, preliminary version of 19 August 2022, open access at
<https://github.com/pdm-book/community>, Lemma 11.8 (p. 81). -/
theorem exists_map_chase_result [Nonempty W] {deps : Set (IND S)} {I : FDChase.AtomSet S C V}
    (T : S.Instance W) (hT : ∀ σ ∈ deps, σ.HoldsIn T) (g : C ⊕ V → W)
    (hg : ∀ R, ∀ t ∈ I.val R, g ∘ t ∈ T R) :
    ∃ G : Term S C V → W, (∀ t, G (.input t) = g t) ∧
      (∀ s : FiniteChaseSequence deps I, ∀ A ∈ s.result, G ∘ A.2 ∈ T A.1) ∧
      ∀ s : InfiniteChaseSequence deps I, ∀ A ∈ s.result, G ∘ A.2 ∈ T A.1 := by
  refine ⟨extend T g, fun _ => rfl, fun s A hA => ?_, fun s A hA => ?_⟩
  · exact extend_sets hT hg s.sets_zero s.step s.length le_rfl A hA
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hA
    exact extend_sets hT hg s.sets_zero (n := i) (fun j _ => s.step j) i le_rfl A hi

end Cslib.Databases.INDChase
