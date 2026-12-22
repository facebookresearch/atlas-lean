/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.MultivaluedDependencies

/-!
# Tautological functional and multivalued dependencies

This file extends `CSLibExt.Databases.MultivaluedDependencies` without changing it.

* `FD.holdsIn_all_iff`: a functional dependency `X → Y` holds in every relation exactly when
  `Y ⊆ X`.
* `MVD.trivial_of_holdsIn_all`: if the multivalued dependency `X ↠ Y` with `X, Y ⊆ U` holds over
  `U` in every relation over `U` with values in a type with two distinct values, then `Y ⊆ X` or
  `X ∪ Y = U`. With `MVD.holdsIn_of_rhs_subset` and `MVD.holdsIn_of_union_eq` this characterizes
  the tautological multivalued dependencies (`MVD.holdsIn_all_iff`).

## References

* S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  Exercise 8.1.
-/

@[expose] public section

namespace Cslib.Databases

variable {A D : Type*}

/-- **Tautological functional dependencies.** A functional dependency $X \to Y$ holds in every
relation, with values in any type, if and only if $Y \subseteq X$. Compare Abiteboul, Hull and
Vianu, *Foundations of Databases*, Exercise 8.1, p. 186, which asks to describe the tautological
dependencies; this characterization is derived here. -/
theorem FD.holdsIn_all_iff {f : FD A} :
    (∀ (V : Type) (r : Set (A → V)), f.HoldsIn r) ↔ f.rhs ⊆ f.lhs := by
  constructor
  · intro h a ha
    by_contra haX
    -- The tuples `True` and `· ∈ X` agree exactly on `X`.
    have := h Prop {fun _ => True, fun c => c ∈ f.lhs} (fun _ => True) (Set.mem_insert _ _)
      (fun c => c ∈ f.lhs) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (fun c hc => (eq_true hc).symm) a ha
    exact haX (this.mp trivial)
  · intro hYX V r t _ u _ hagree a ha
    exact hagree a (hYX ha)

/-- **Only trivial multivalued dependencies are tautologies.** Let $X, Y \subseteq U$ and let
$D$ have two distinct values. If $X \twoheadrightarrow Y$ holds over $U$ in every relation over
$U$ with values in $D$, then $Y \subseteq X$ or $X \cup Y = U$. Compare Abiteboul, Hull and
Vianu, *Foundations of Databases*, Exercise 8.1, p. 186, which asks to describe the tautological
dependencies; this necessity result is derived here. -/
theorem MVD.trivial_of_holdsIn_all [Fintype A] [DecidableEq A] [DecidableEq D]
    {U X Y : Finset A} (hX : X ⊆ U) (hY : Y ⊆ U) {d₀ d₁ : D} (hd : d₀ ≠ d₁)
    (h : ∀ r : Finset (Tuple A D), IsOver U r → MVD.HoldsIn U ⟨X, Y⟩ r) :
    Y ⊆ X ∨ X ∪ Y = U := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hYX, hXYU⟩ := hcon
  obtain ⟨a, haY, haX⟩ := Finset.not_subset.mp hYX
  obtain ⟨b, hbU, hbXY⟩ : ∃ b ∈ U, b ∉ X ∪ Y := by
    by_contra hall
    refine hXYU (Finset.Subset.antisymm (Finset.union_subset hX hY) fun c hc => ?_)
    by_contra hc'
    exact hall ⟨c, hc, hc'⟩
  have hbX : b ∉ X := fun hb => hbXY (Finset.mem_union_left _ hb)
  have hbY : b ∉ Y := fun hb => hbXY (Finset.mem_union_right _ hb)
  -- Two tuples over `U` that agree exactly on `X`: `d₀` everywhere, and `d₁` off `X`.
  let t : Tuple A D := fun c => if c ∈ U then some d₀ else none
  let u : Tuple A D := fun c => if c ∈ U then (if c ∈ X then some d₀ else some d₁) else none
  have hr : IsOver U ({t, u} : Finset (Tuple A D)) := by
    intro s hs c
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · by_cases hc : c ∈ U
      · simp [t, hc]
      · simp [t, hc]
    · by_cases hc : c ∈ U
      · by_cases hcX : c ∈ X
        · simp [u, hc, hcX]
        · simp [u, hc, hcX]
      · simp [u, hc]
  obtain ⟨w, hw, hwt, hwu⟩ := (MVD.holdsIn_iff_exchange hr hX hY).mp (h _ hr) t
    (Finset.mem_insert_self t _) u (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    fun c hc => by simp [t, u, hX hc, hc]
  -- The exchanged tuple takes `d₀` at `a ∈ Y \ X` and `d₁` at `b ∈ U \ (X ∪ Y)`.
  have hwa : w a = some d₀ := by
    rw [hwt a (Finset.mem_union_right _ haY)]
    simp [t, hY haY]
  have hwb : w b = some d₁ := by
    rw [hwu b (Finset.mem_sdiff.mpr ⟨hbU, hbY⟩)]
    simp [u, hbU, hbX]
  rw [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · simp [t, hbU, hd] at hwb
  · simp [u, hY haY, haX, hd.symm] at hwa

/-- **Tautological multivalued dependencies.** Let $X, Y \subseteq U$ and let $D$ have two
distinct values. Then $X \twoheadrightarrow Y$ holds over $U$ in every relation over $U$ with
values in $D$ if and only if $Y \subseteq X$ or $X \cup Y = U$. Compare Abiteboul, Hull and
Vianu, *Foundations of Databases*, Exercise 8.1, p. 186, which asks to describe the tautological
dependencies; this characterization is derived here. -/
theorem MVD.holdsIn_all_iff [Fintype A] [DecidableEq A] [DecidableEq D] {U X Y : Finset A}
    (hX : X ⊆ U) (hY : Y ⊆ U) {d₀ d₁ : D} (hd : d₀ ≠ d₁) :
    (∀ r : Finset (Tuple A D), IsOver U r → MVD.HoldsIn U ⟨X, Y⟩ r) ↔
      Y ⊆ X ∨ X ∪ Y = U := by
  refine ⟨MVD.trivial_of_holdsIn_all hX hY hd, ?_⟩
  rintro (hYX | hXY) r hr
  · exact MVD.holdsIn_of_rhs_subset hr hX hYX
  · exact MVD.holdsIn_of_union_eq hr hXY

end Cslib.Databases
