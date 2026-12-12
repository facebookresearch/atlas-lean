/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Basic
public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Reductions.Tiling
public import Mathlib.Tactic.Abel

/-!
# The language of functional equations

Sections 4 and 5 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024). A functional equation on `α : G → H` asserts that the
translates `α (x + h j) + E j` partition `H` for every `x`. A property of functions `G → H` is
*expressible* if it is the set of solutions of finitely many functional equations, and *weakly
expressible* if it is the projection of an expressible property of pairs `(α, β)` with `β`
valued in an auxiliary finite group. Theorem 4.1 turns an aperiodic weakly expressible property
into an aperiodic system of tiling equations; we also record the closure properties of
Lemma 4.22 and the basic library of Section 5.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

/-- A functional equation `⊎_{j < J} (α (x + shift j) + E j) = H`, given by its shifts and
sets. -/
structure FunEq (G H : Type*) where
  /-- The number of terms. -/
  J : ℕ
  /-- The shift of each term. -/
  shift : Fin J → G
  /-- The set of each term. -/
  E : Fin J → Set H

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- `α` solves the functional equation `e`: for every `x`, the sets `α (x + e.shift j) + e.E j`
partition `H`, that is, every `y ∈ H` lies in exactly one of them. -/
def FunEq.Holds (e : FunEq G H) (α : G → H) : Prop :=
  ∀ x : G, ∀ y : H, ∃! j : Fin e.J, y - α (x + e.shift j) ∈ e.E j

/-- A property of functions `G → H` is expressible if it is equivalent to a finite system of
functional equations. -/
def Expressible (P : (G → H) → Prop) : Prop :=
  ∃ S : List (FunEq G H), ∀ α, P α ↔ ∀ e ∈ S, e.Holds α

/-- A property of functions `G → H` is weakly expressible if, for some finite abelian group `K`,
it is the existential projection of an expressible property of functions `G → H × K`. -/
def WeaklyExpressible (P : (G → H) → Prop) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (Q : (G → H × K) → Prop),
    Expressible Q ∧ ∀ α, P α ↔ ∃ β : G → K, Q (fun x => (α x, β x))

/-- A function `α : G → H` is periodic if it is invariant under a subgroup of finite index. -/
def IsPeriodicFun (α : G → H) : Prop :=
  ∃ Λ : AddSubgroup G, Λ.FiniteIndex ∧ ∀ x, ∀ h ∈ Λ, α (x + h) = α x

/-- A property is aperiodic if some function has it and every function with it is
non-periodic. -/
def IsAperiodicProperty (P : (G → H) → Prop) : Prop :=
  (∃ α, P α) ∧ ∀ α, P α → ¬ IsPeriodicFun α

/-! ### Reindexing functional equations -/

namespace FunEq

/-- Pull a functional equation on functions `G → H₁` back along `φ : H →+ H₁` by taking
preimages of its sets. -/
def comap {H₁ : Type*} [AddCommGroup H₁] (e : FunEq G H₁) (φ : H →+ H₁) : FunEq G H :=
  ⟨e.J, e.shift, fun j => φ ⁻¹' e.E j⟩

/-- For surjective `φ`, `α` solves `e.comap φ` if and only if `φ ∘ α` solves `e`. -/
theorem holds_comap {H₁ : Type*} [AddCommGroup H₁] (e : FunEq G H₁) (φ : H →+ H₁)
    (hφ : Function.Surjective φ) (α : G → H) :
    (e.comap φ).Holds α ↔ e.Holds (fun x => φ (α x)) := by
  simp only [Holds, comap, Set.mem_preimage, map_sub]
  constructor
  · intro h x y
    obtain ⟨y, rfl⟩ := hφ y
    exact h x y
  · intro h x y
    exact h x (φ y)

/-- Transport a functional equation on functions `G' → H` along `ι : G' →+ G` by mapping its
shifts. -/
def pull {G' : Type*} [AddCommGroup G'] (e : FunEq G' H) (ι : G' →+ G) : FunEq G H :=
  ⟨e.J, fun j => ι (e.shift j), e.E⟩

/-- `α` solves `e.pull ι` if and only if every restriction `x' ↦ α (x₀ + ι x')` solves `e`. -/
theorem holds_pull {G' : Type*} [AddCommGroup G'] (e : FunEq G' H) (ι : G' →+ G) (α : G → H) :
    (e.pull ι).Holds α ↔ ∀ x₀ : G, e.Holds (fun x' => α (x₀ + ι x')) := by
  simp only [Holds, pull]
  constructor
  · intro h x₀ x' y
    simpa only [map_add, add_assoc] using h (x₀ + ι x') y
  · intro h x y
    simpa only [zero_add, map_zero, add_zero] using h x 0 y

/-- The functional equation `(α (x) + H') ⊎ (α (x + t) + (H \ H')) = H`. -/
def pair (t : G) (H' : AddSubgroup H) : FunEq G H :=
  ⟨2, ![0, t], ![(H' : Set H), (H' : Set H)ᶜ]⟩

/-- `α` solves `pair t H'` if and only if `α x - α (x + t) ∈ H'` for every `x`
(the equation in the proof of Proposition 5.3). -/
theorem holds_pair (t : G) (H' : AddSubgroup H) (α : G → H) :
    (pair t H').Holds α ↔ ∀ x, α x - α (x + t) ∈ H' := by
  change (∀ x y, ∃! j : Fin 2, y - α (x + ![0, t] j) ∈ ![(H' : Set H), (H' : Set H)ᶜ] j) ↔ _
  constructor
  · intro h x
    by_contra hx
    obtain ⟨j, -, hj⟩ := h x (α x)
    have h0 := hj 0 (by simp)
    have h1 := hj 1 (by simpa using hx)
    exact absurd (h0.trans h1.symm) (by decide)
  · intro h x y
    have key : y - α x ∈ H' ↔ y - α (x + t) ∈ H' := by
      have : y - α (x + t) = (y - α x) + (α x - α (x + t)) := by abel
      rw [this, H'.add_mem_cancel_right (h x)]
    by_cases hy : y - α x ∈ H'
    · refine ⟨0, by simpa using hy, fun j hj => ?_⟩
      fin_cases j
      · rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          Set.mem_compl_iff, SetLike.mem_coe] at hj
        exact absurd (key.1 hy) hj
    · refine ⟨1, by simpa using fun h' => hy (key.2 h'), fun j hj => ?_⟩
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, SetLike.mem_coe, add_zero] at hj
        exact absurd hj hy
      · rfl

end FunEq

theorem Expressible.congr {P Q : (G → H) → Prop} (hP : Expressible P) (h : ∀ α, P α ↔ Q α) :
    Expressible Q := by
  obtain ⟨S, hS⟩ := hP
  exact ⟨S, fun α => (h α).symm.trans (hS α)⟩

/-- Composing an expressible property with a surjective homomorphism `φ : H →+ H₁` gives an
expressible property (the expressible case of Lemma 4.22(i)). -/
theorem Expressible.comp_surjective {H₁ : Type*} [AddCommGroup H₁] {P : (G → H₁) → Prop}
    (hP : Expressible P) (φ : H →+ H₁) (hφ : Function.Surjective φ) :
    Expressible (fun α : G → H => P (fun x => φ (α x))) := by
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.map (fun e => e.comap φ), fun α => ?_⟩
  dsimp only
  rw [hS, List.forall_mem_map]
  exact forall₂_congr fun e _ => (e.holds_comap φ hφ α).symm

/-- **Pullback** of an expressible property along any homomorphism `ι : G' →+ G` (the expressible
case of Lemma 4.22(ii)). -/
theorem Expressible.pullback {G' : Type*} [AddCommGroup G'] {P : (G' → H) → Prop}
    (hP : Expressible P) (ι : G' →+ G) :
    Expressible (fun α : G → H => ∀ x₀ : G, P (fun x' => α (x₀ + ι x'))) := by
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.map (fun e => e.pull ι), fun α => ?_⟩
  rw [List.forall_mem_map]
  simp only [hS, FunEq.holds_pull]
  exact ⟨fun h e he x₀ => h x₀ e he, fun h x₀ e he => h e he x₀⟩

/-! ### Closure properties (Lemma 4.22) -/

theorem Expressible.weaklyExpressible {P : (G → H) → Prop} (hP : Expressible P) :
    WeaklyExpressible P := by
  refine ⟨PUnit, inferInstance, inferInstance, fun γ => P (fun x => (γ x).1),
    hP.comp_surjective (AddMonoidHom.fst H PUnit) Prod.fst_surjective, fun α => ?_⟩
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

theorem Expressible.and {P Q : (G → H) → Prop} (hP : Expressible P) (hQ : Expressible Q) :
    Expressible (fun α => P α ∧ Q α) := by
  obtain ⟨S, hS⟩ := hP
  obtain ⟨T, hT⟩ := hQ
  refine ⟨S ++ T, fun α => ?_⟩
  dsimp only
  rw [hS, hT, List.forall_mem_append]

theorem WeaklyExpressible.and {P Q : (G → H) → Prop} (hP : WeaklyExpressible P)
    (hQ : WeaklyExpressible Q) : WeaklyExpressible (fun α => P α ∧ Q α) := by
  obtain ⟨K₁, _, _, Q₁, hQ₁, hP⟩ := hP
  obtain ⟨K₂, _, _, Q₂, hQ₂, hQ⟩ := hQ
  refine ⟨K₁ × K₂, inferInstance, inferInstance,
    fun γ => Q₁ (fun x => ((γ x).1, (γ x).2.1)) ∧ Q₂ (fun x => ((γ x).1, (γ x).2.2)), ?_, ?_⟩
  · exact (hQ₁.comp_surjective ((AddMonoidHom.id H).prodMap (AddMonoidHom.fst K₁ K₂))
      (Function.surjective_id.prodMap Prod.fst_surjective)).and
      (hQ₂.comp_surjective ((AddMonoidHom.id H).prodMap (AddMonoidHom.snd K₁ K₂))
      (Function.surjective_id.prodMap Prod.snd_surjective))
  · intro α
    dsimp only
    rw [hP, hQ]
    constructor
    · rintro ⟨⟨β₁, h₁⟩, ⟨β₂, h₂⟩⟩
      exact ⟨fun x => (β₁ x, β₂ x), h₁, h₂⟩
    · rintro ⟨β, h₁, h₂⟩
      exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

theorem WeaklyExpressible.congr {P Q : (G → H) → Prop} (hP : WeaklyExpressible P)
    (h : ∀ α, P α ↔ Q α) : WeaklyExpressible Q := by
  obtain ⟨K, i₁, i₂, R, hR, hP⟩ := hP
  exact ⟨K, i₁, i₂, R, hR, fun α => (h α).symm.trans (hP α)⟩

/-- A single functional equation is expressible. -/
theorem FunEq.expressible (e : FunEq G H) : Expressible e.Holds :=
  ⟨[e], fun α => by simp⟩

/-- The property that always holds is expressible. -/
theorem expressible_true : Expressible (fun _ : G → H => True) :=
  ⟨[], fun α => by simp⟩

/-- **Lift and reindexing** (Lemma 4.22(i)): composing with a surjective homomorphism
`φ : H →+ H₁` preserves weak expressibility. -/
theorem WeaklyExpressible.comp_surjective {H₁ : Type*} [AddCommGroup H₁] {P : (G → H₁) → Prop}
    (hP : WeaklyExpressible P) (φ : H →+ H₁) (hφ : Function.Surjective φ) :
    WeaklyExpressible (fun α : G → H => P (fun x => φ (α x))) := by
  obtain ⟨K, _, _, Q, hQ, hP⟩ := hP
  refine ⟨K, inferInstance, inferInstance, fun γ => Q (fun x => (φ (γ x).1, (γ x).2)),
    hQ.comp_surjective (φ.prodMap (AddMonoidHom.id K)) (hφ.prodMap Function.surjective_id),
    fun α => hP _⟩

/-- **Existential quantification** (Lemma 4.22(iv)). -/
theorem WeaklyExpressible.exists_snd {K : Type} [AddCommGroup K] [Finite K]
    {P : (G → H × K) → Prop} (hP : WeaklyExpressible P) :
    WeaklyExpressible (fun α : G → H => ∃ β : G → K, P (fun x => (α x, β x))) := by
  obtain ⟨K', _, _, Q, hQ, hP⟩ := hP
  refine ⟨K × K', inferInstance, inferInstance,
    fun γ => Q (fun x => (((γ x).1, (γ x).2.1), (γ x).2.2)),
    hQ.comp_surjective (AddEquiv.prodAssoc (M := H) (N := K) (P := K')).symm.toAddMonoidHom
      (AddEquiv.prodAssoc (M := H) (N := K) (P := K')).symm.surjective, fun α => ?_⟩
  simp only [hP]
  constructor
  · rintro ⟨β, β', h⟩
    exact ⟨fun x => (β x, β' x), h⟩
  · rintro ⟨β, h⟩
    exact ⟨fun x => (β x).1, fun x => (β x).2, h⟩

/-- **Pullback** (Lemma 4.22(ii)): a property of functions on `G'` holding at every base point
along a homomorphism `ι : G' →+ G`. -/
theorem WeaklyExpressible.pullback {G' : Type*} [AddCommGroup G'] {P : (G' → H) → Prop}
    (hP : WeaklyExpressible P) (ι : G' →+ G) :
    WeaklyExpressible (fun α : G → H => ∀ x₀ : G, P (fun x' => α (x₀ + ι x'))) := by
  sorry

/-! ### A library of expressible properties (Section 5) -/

/-- **Constancy modulo a subgroup** (Proposition 5.3): for finitely generated `G`, taking values
in a single coset of `H'` is expressible. -/
theorem expressible_mem_coset [AddGroup.FG G] (H' : AddSubgroup H) :
    Expressible (fun α : G → H => ∃ c : H, ∀ x, α x - c ∈ H') := by
  obtain ⟨-, T, -, hT⟩ := AddGroup.fg_iff'.1 ‹AddGroup.FG G›
  refine ⟨T.toList.map (fun t => FunEq.pair t H'), fun α => ?_⟩
  rw [List.forall_mem_map]
  simp only [Finset.mem_toList, FunEq.holds_pair]
  constructor
  · rintro ⟨c, hc⟩ t - x
    have : α x - α (x + t) = (α x - c) - (α (x + t) - c) := by abel
    rw [this]
    exact H'.sub_mem (hc x) (hc (x + t))
  · intro h
    refine ⟨α 0, fun x => ?_⟩
    let L : AddSubgroup G :=
      { carrier := {g | ∀ y, α (y + g) - α y ∈ H'}
        zero_mem' := fun y => by simp
        add_mem' := fun {g₁ g₂} hg₁ hg₂ y => by
          have := H'.add_mem (hg₂ (y + g₁)) (hg₁ y)
          rwa [sub_add_sub_cancel, add_assoc] at this
        neg_mem' := fun {g} hg y => by
          have := H'.neg_mem (hg (y + -g))
          rwa [neg_add_cancel_right, neg_sub] at this }
    have hL : AddSubgroup.closure (T : Set G) ≤ L := (AddSubgroup.closure_le L).2 fun t ht y => by
      have := H'.neg_mem (h t ht y)
      rwa [neg_sub] at this
    have hx : x ∈ L := hL (hT ▸ AddSubgroup.mem_top x)
    simpa using hx 0

/-- **Periodicity along a vector** (a case of Corollary 5.4). -/
theorem expressible_periodic (v : G) : Expressible (fun α : G → H => ∀ x, α (x + v) = α x) :=
  ((FunEq.pair v (⊥ : AddSubgroup H)).expressible).congr fun α => by
    rw [FunEq.holds_pair]
    simp only [AddSubgroup.mem_bot, sub_eq_zero]
    exact forall_congr' fun x => eq_comm

/-- **Linear constraints up to a constant** (Corollary 5.5, in homomorphism form): for finitely
generated `G` and a homomorphism `φ : H →+ C`, constancy of `φ ∘ α` is expressible. -/
theorem expressible_const_comp [AddGroup.FG G] {C : Type*} [AddCommGroup C] (φ : H →+ C) :
    Expressible (fun α : G → H => ∃ c : C, ∀ x, φ (α x) = c) :=
  (expressible_mem_coset φ.ker).congr fun α => by
    simp only [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact ⟨fun ⟨c, hc⟩ => ⟨φ c, hc⟩, fun ⟨c, hc⟩ => ⟨α 0, fun x => (hc x).trans (hc 0).symm⟩⟩

/-! ### From functional equations to tilings (Theorem 4.1) -/

/-- **Converting an aperiodic weakly expressible property into an aperiodic system of tiling
equations** (Theorem 4.1 with the reduction of Theorem 4.16 to Theorem 3.4). -/
theorem exists_aperiodicTilingSystem_of_weaklyExpressible {G H : Type} [AddCommGroup G]
    [AddCommGroup H] [Finite H] {P : (G → H) → Prop} (hP : WeaklyExpressible P)
    (hap : IsAperiodicProperty P) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K) (M : ℕ) (F : Fin M → Set (G × K)),
      0 < M ∧ (∀ i, (F i).Finite) ∧ (∀ i, (F i).Nonempty) ∧ IsAperiodicTilingSystem F := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
