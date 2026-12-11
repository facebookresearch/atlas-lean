/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.SupportedSynthesis
public import CSLibExt.Computability.Automata.Register.WQOSynthesis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# One-register deterministic collapse from bounded snapshot certificates

This module proves the syntactic deterministic collapse of Theorem 2 of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021) under the additional hypothesis `QFOrbitGuards M` (quantifier-free
one-point orbit guards), over any oligomorphic relational structure admitting WQO.

The automaton stores a bounded *certificate* (see `WQOSynthesis`): a labeled tuple of atoms whose
configurations lie among those reachable along the input read so far and contain all configurations
reachable along some word. Its control state is an orbit representative of the stored tuple, the
register allocation, and the labels. On each input it moves along the one-point orbit of the input
atom over the stored tuple (a quantifier-free guard), takes successors, and shrinks them to the
atoms of a word of bounded reachable size given by WQO (`exists_bounded_dominated_reachable`). The
shrink is chosen once per orbit and transported by automorphisms, which is where `QFOrbitGuards`
is used.

## Main results

* `exists_shrink_step`: one successor-and-shrink step with register allocation.
* `draRecognizable_of_bounded_dominated_reachable`: the certificate automaton is a syntactic DRA.
* `oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards`: one-register deterministic collapse under
  quantifier-free orbit guards.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 2 and Section 8.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Labeled certificates -/

section Labeled

variable {Sig : ℕ → Type*} {Atom S Q X : Type*} {M : RelStructure Sig Atom}

/-- One-register configurations whose register holds some `v j` and whose state, mapped by `ι`,
is among the labels `P j`. -/
def labeledCert (ι : Q → X) {d : ℕ} (v : Fin d → Atom) (P : Fin d → Set X) :
    Set (Config Q Atom 1) :=
  {c | ∃ j, ι c.state ∈ P j ∧ c.regs = fun _ => some (v j)}

theorem smul_mem_labeledCert {G : Type*} [Group G] [MulAction G Atom] {ι : Q → X} {d : ℕ}
    {v : Fin d → Atom} {P : Fin d → Set X} {c : Config Q Atom 1}
    (h : c ∈ labeledCert ι v P) (g : G) : g • c ∈ labeledCert ι (g • v) P := by
  obtain ⟨j, hj, hreg⟩ := h
  refine ⟨j, hj, funext fun i => ?_⟩
  change g • c.regs i = some (g • v j)
  rw [hreg]
  rfl

theorem reachable_actWord_subset_labeledCert (A : RegisterAutomaton M S Q 1) {ι : Q → X}
    {d : ℕ} {v : Fin d → Atom} {P : Fin d → Set X} {u : List (S × Atom)}
    (h : A.reachable u ⊆ labeledCert ι v P) (g : RelAut M) :
    A.reachable (actWord g u) ⊆ labeledCert ι (g • v) P := by
  intro c hc
  rw [A.reachable_actWord, Set.mem_smul_set_iff_inv_smul_mem] at hc
  have h1 := smul_mem_labeledCert (h hc) g
  rwa [smul_inv_smul] at h1

/-- If `labeledCert ι (τ • v) P ⊆ A.post D₀ p` and `πt` maps every configuration of `D₀` into
`A.reachable w`, then `labeledCert ι ((πt * τ) • v) P ⊆ A.reachable (w ++ [actLetter πt p])`. -/
theorem labeledCert_subset_reachable_append (A : RegisterAutomaton M S Q 1) {ι : Q → X}
    {d : ℕ} {v : Fin d → Atom} {P : Fin d → Set X} {D₀ : Set (Config Q Atom 1)}
    {p : S × Atom} {τ πt : RelAut M} {w : List (S × Atom)}
    (hsub : labeledCert ι (τ • v) P ⊆ A.post D₀ p) (hD₀ : ∀ c ∈ D₀, πt • c ∈ A.reachable w) :
    labeledCert ι ((πt * τ) • v) P ⊆ A.reachable (w ++ [actLetter πt p]) := by
  rw [A.reachable_append_singleton]
  intro c hc
  have h1 : πt⁻¹ • c ∈ labeledCert ι (τ • v) P := by
    have h2 := smul_mem_labeledCert hc πt⁻¹
    rwa [← mul_smul, inv_mul_cancel_left] at h2
  obtain ⟨c₀, hc₀, hstep⟩ := hsub h1
  refine ⟨πt • c₀, hD₀ c₀ hc₀, ?_⟩
  have h3 := (A.step_aut πt).mpr hstep
  rwa [smul_inv_smul] at h3

/-- Successor configurations of configurations holding `none` or some `v j` hold the input atom
or some `v j`. -/
theorem post_regs_mem (A : RegisterAutomaton M S Q 1) {d : ℕ} {v : Fin d → Atom}
    {D₀ : Set (Config Q Atom 1)} (hD₀ : ∀ c ∈ D₀, c.regs 0 = none ∨ ∃ j, c.regs 0 = some (v j))
    {p : S × Atom} {c' : Config Q Atom 1} (hc' : c' ∈ A.post D₀ p) {a : Atom}
    (ha : c'.regs 0 = some a) : a = p.2 ∨ ∃ j, v j = a := by
  obtain ⟨c₀, hc₀, t, -, -, -, -, -, hregs⟩ := hc'
  rw [hregs] at ha
  cases hst : t.store with
  | none =>
    simp only [hst, Config.update] at ha
    rcases hD₀ c₀ hc₀ with h | ⟨j, hj⟩
    · rw [h] at ha
      cases ha
    · rw [hj] at ha
      exact Or.inr ⟨j, Option.some.inj ha⟩
  | some i =>
    rw [Fin.eq_zero i] at hst
    simp only [hst, Config.update, Function.update_self] at ha
    exact Or.inl (Option.some.inj ha).symm

end Labeled

/-- A labeled tuple `(v, P)` is *valid* for `A` and `B` if there is a word `u` whose reachable
sets in `A` and `B` lie in `labeledCert Sum.inl v P` and `labeledCert Sum.inr v P`, respectively. -/
def CertValid {Sig : ℕ → Type*} {Atom S Q₁ Q₂ : Type*} {M : RelStructure Sig Atom}
    (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1) {d : ℕ}
    (v : Fin d → Atom) (P : Fin d → Set (Q₁ ⊕ Q₂)) : Prop :=
  ∃ u, A.reachable u ⊆ labeledCert Sum.inl v P ∧ B.reachable u ⊆ labeledCert Sum.inr v P

theorem CertValid.smul {Sig : ℕ → Type*} {Atom S Q₁ Q₂ : Type*} {M : RelStructure Sig Atom}
    {A : RegisterAutomaton M S Q₁ 1} {B : RegisterAutomaton M S Q₂ 1} {d : ℕ}
    {v : Fin d → Atom} {P : Fin d → Set (Q₁ ⊕ Q₂)} (h : CertValid A B v P) (g : RelAut M) :
    CertValid A B (g • v) P := by
  obtain ⟨u, hA, hB⟩ := h
  exact ⟨actWord g u, reachable_actWord_subset_labeledCert A hA g,
    reachable_actWord_subset_labeledCert B hB g⟩

/-! ### One successor-and-shrink step -/

section Shrink

variable {Sig : ℕ → Type*} {Atom S : Type*} {M : RelStructure Sig Atom} {Q₁ Q₂ : Type}
  [Finite Q₁] [Finite Q₂]

/-- **Successor-and-shrink step.** Suppose `Q₁` and `Q₂` are finite, register `0` is defined along
all nonempty words in `A` and `B`, `K₀ ≤ r`, and every nonempty word has a nonempty word of joint
reachable size at most `K₀` whose reachable sets in `A` and `B` it contains. Given
`v : Fin d → Atom`,
`ρ : Fin d ↪ Fin r`, sets `DA₀` and `DB₀` whose configurations have register `0` empty or equal to
some `v j` and that contain `A.reachable u` and `B.reachable u`, and an input letter `p`, there
exist `d' ≤ r`, `v' : Fin d' → Atom`, `ρ' : Fin d' ↪ Fin r`, labels `P'`, and an optional store
register `st` such that `(v', P')` is valid for `A` and `B`, its two labeled certificates lie in
`A.post DA₀ p` and `B.post DB₀ p`, and updating registers storing `π • v` along `ρ` at `st` with
`a = πt • p.2` (where `πt` agrees with `π` on `v`) stores `πt • v'` along `ρ'`. -/
theorem exists_shrink_step (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1)
    (hAdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A.reachable w, (c.regs 0).isSome)
    (hBdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ B.reachable w, (c.regs 0).isSome)
    {K₀ r : ℕ} (hK₀r : K₀ ≤ r)
    (hK : ∀ v : List (S × Atom), v ≠ [] → ∃ u : List (S × Atom), u ≠ [] ∧
      A.reachable u ⊆ A.reachable v ∧ B.reachable u ⊆ B.reachable v ∧ reachSize A B u ≤ K₀)
    {d : ℕ} (v : Fin d → Atom) (ρ : Fin d ↪ Fin r)
    (DA₀ : Set (Config Q₁ Atom 1)) (DB₀ : Set (Config Q₂ Atom 1))
    (hDA₀ : ∀ c ∈ DA₀, c.regs 0 = none ∨ ∃ j, c.regs 0 = some (v j))
    (hDB₀ : ∀ c ∈ DB₀, c.regs 0 = none ∨ ∃ j, c.regs 0 = some (v j))
    {u : List (S × Atom)} (huA : A.reachable u ⊆ DA₀) (huB : B.reachable u ⊆ DB₀)
    (p : S × Atom) :
    ∃ (d' : ℕ) (_ : d' ≤ r) (v' : Fin d' → Atom) (ρ' : Fin d' ↪ Fin r)
      (P' : Fin d' → Set (Q₁ ⊕ Q₂)) (st : Option (Fin r)),
      CertValid A B v' P' ∧ labeledCert Sum.inl v' P' ⊆ A.post DA₀ p ∧
      labeledCert Sum.inr v' P' ⊆ B.post DB₀ p ∧
      ∀ (regs : Fin r → Option Atom) (π πt : RelAut M) (a : Atom),
        (∀ j, regs (ρ j) = some (π • v j)) → (∀ j, πt • v j = π • v j) → πt • p.2 = a →
        ∀ k, Config.update regs st a (ρ' k) = some (πt • v' k) := by
  classical
  have hvA : A.reachable (u ++ [p]) ⊆ A.post DA₀ p := by
    rw [A.reachable_append_singleton]
    exact A.post_mono huA p
  have hvB : B.reachable (u ++ [p]) ⊆ B.post DB₀ p := by
    rw [B.reachable_append_singleton]
    exact B.post_mono huB p
  obtain ⟨u', hu'ne, hu'A, hu'B, hu'sz⟩ := hK (u ++ [p]) (by simp)
  let T : Finset Atom :=
    ((A.reachable_finite u').toFinset.biUnion fun c => (c.regs 0).toFinset) ∪
      ((B.reachable_finite u').toFinset.biUnion fun c => (c.regs 0).toFinset)
  have hone : ∀ o : Option Atom, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  have hTcard : T.card ≤ r := by
    calc T.card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ (A.reachable_finite u').toFinset.card * 1 + (B.reachable_finite u').toFinset.card * 1 :=
          Nat.add_le_add (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => hone _)
            (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => hone _)
      _ = reachSize A B u' := by
          simp [reachSize, Set.ncard_eq_toFinset_card _ (A.reachable_finite u'),
            Set.ncard_eq_toFinset_card _ (B.reachable_finite u')]
      _ ≤ r := hu'sz.trans hK₀r
  have hTmem : ∀ a ∈ T, a = p.2 ∨ ∃ j, v j = a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨c, hc, ha'⟩ := Finset.mem_biUnion.mp h
      exact post_regs_mem A hDA₀ (hvA (hu'A ((A.reachable_finite u').mem_toFinset.mp hc)))
        (Option.mem_toFinset.mp ha')
    · obtain ⟨c, hc, ha'⟩ := Finset.mem_biUnion.mp h
      exact post_regs_mem B hDB₀ (hvB (hu'B ((B.reachable_finite u').mem_toFinset.mp hc)))
        (Option.mem_toFinset.mp ha')
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let v' : Fin T.card → Atom := fun k => (e k).1
  have hv'inj : Function.Injective v' := fun k₁ k₂ h => e.injective (Subtype.ext h)
  have hv'T : ∀ k, v' k ∈ T := fun k => (e k).2
  let P' : Fin T.card → Set (Q₁ ⊕ Q₂) := fun k => {x | match x with
    | .inl q => (⟨q, fun _ => some (v' k)⟩ : Config Q₁ Atom 1) ∈ A.post DA₀ p
    | .inr q => (⟨q, fun _ => some (v' k)⟩ : Config Q₂ Atom 1) ∈ B.post DB₀ p}
  have hcertA : labeledCert Sum.inl v' P' ⊆ A.post DA₀ p := by
    rintro c ⟨k, hk, hreg⟩
    have hc : c = ⟨c.state, fun _ => some (v' k)⟩ := Config.ext rfl hreg
    rw [hc]
    exact hk
  have hcertB : labeledCert Sum.inr v' P' ⊆ B.post DB₀ p := by
    rintro c ⟨k, hk, hreg⟩
    have hc : c = ⟨c.state, fun _ => some (v' k)⟩ := Config.ext rfl hreg
    rw [hc]
    exact hk
  have hvalid : CertValid A B v' P' := by
    refine ⟨u', fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hAdef u' hu'ne c hc)
      have haT : a ∈ T := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨c, (A.reachable_finite u').mem_toFinset.mpr hc, by simp [ha]⟩)
      have hk : v' (e.symm ⟨a, haT⟩) = a := by simp [v']
      have hreg : c.regs = fun _ => some (v' (e.symm ⟨a, haT⟩)) := by
        funext i
        rw [Fin.eq_zero i, ha, hk]
      refine ⟨e.symm ⟨a, haT⟩, ?_, hreg⟩
      have hc' : (⟨c.state, fun _ => some (v' (e.symm ⟨a, haT⟩))⟩ : Config Q₁ Atom 1) = c :=
        Config.ext rfl hreg.symm
      change (⟨c.state, fun _ => some (v' (e.symm ⟨a, haT⟩))⟩ : Config Q₁ Atom 1) ∈ A.post DA₀ p
      rw [hc']
      exact hvA (hu'A hc)
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hBdef u' hu'ne c hc)
      have haT : a ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨c, (B.reachable_finite u').mem_toFinset.mpr hc, by simp [ha]⟩)
      have hk : v' (e.symm ⟨a, haT⟩) = a := by simp [v']
      have hreg : c.regs = fun _ => some (v' (e.symm ⟨a, haT⟩)) := by
        funext i
        rw [Fin.eq_zero i, ha, hk]
      refine ⟨e.symm ⟨a, haT⟩, ?_, hreg⟩
      have hc' : (⟨c.state, fun _ => some (v' (e.symm ⟨a, haT⟩))⟩ : Config Q₂ Atom 1) = c :=
        Config.ext rfl hreg.symm
      change (⟨c.state, fun _ => some (v' (e.symm ⟨a, haT⟩))⟩ : Config Q₂ Atom 1) ∈ B.post DB₀ p
      rw [hc']
      exact hvB (hu'B hc)
  by_cases hcase : p.2 ∈ T ∧ ∀ j, v j ≠ p.2
  · let kStar : Fin T.card := e.symm ⟨p.2, hcase.1⟩
    have hkStar : v' kStar = p.2 := by simp [v', kStar]
    have hother : ∀ k, k ≠ kStar → ∃ j, v j = v' k := by
      intro k hk
      rcases hTmem (v' k) (hv'T k) with h | h
      · exact absurd (hv'inj (h.trans hkStar.symm)) hk
      · exact h
    let jOf (k : Fin T.card) (hk : k ≠ kStar) : Fin d := Classical.choose (hother k hk)
    have hjOf : ∀ k hk, v (jOf k hk) = v' k := fun k hk => Classical.choose_spec (hother k hk)
    let kept : Finset (Fin r) := (Finset.univ.erase kStar).attach.image fun k =>
      ρ (jOf k.1 (Finset.mem_erase.mp k.2).1)
    have hkept_mem : ∀ k (hk : k ≠ kStar), ρ (jOf k hk) ∈ kept := fun k hk =>
      Finset.mem_image.mpr
        ⟨⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩
    have hkept_lt : kept.card < (Finset.univ : Finset (Fin r)).card := by
      have hkpos : 0 < T.card := Fin.pos kStar
      calc kept.card ≤ (Finset.univ.erase kStar).attach.card := Finset.card_image_le
        _ = (Finset.univ.erase kStar).card := Finset.card_attach
        _ = T.card - 1 := by simp [Finset.card_erase_of_mem]
        _ < T.card := Nat.sub_lt hkpos Nat.zero_lt_one
        _ ≤ r := hTcard
        _ = (Finset.univ : Finset (Fin r)).card := by simp
    have hexFree : ∃ i : Fin r, i ∉ kept := by
      by_contra hAll
      push Not at hAll
      exact not_lt_of_ge (Finset.card_le_card fun i _ => hAll i) hkept_lt
    let iStar : Fin r := Classical.choose hexFree
    have hiStar : iStar ∉ kept := Classical.choose_spec hexFree
    let ρ' : Fin T.card ↪ Fin r :=
      ⟨fun k => if hk : k = kStar then iStar else ρ (jOf k hk), by
        intro k₁ k₂ hEq
        by_cases h₁ : k₁ = kStar <;> by_cases h₂ : k₂ = kStar
        · exact h₁.trans h₂.symm
        · exfalso
          simp only [h₁, h₂, ↓reduceDIte] at hEq
          exact hiStar (hEq ▸ hkept_mem k₂ h₂)
        · exfalso
          simp only [h₁, h₂, ↓reduceDIte] at hEq
          exact hiStar (hEq.symm ▸ hkept_mem k₁ h₁)
        · simp only [h₁, h₂, ↓reduceDIte] at hEq
          have hj := ρ.injective hEq
          exact hv'inj ((hjOf k₁ h₁).symm.trans ((congrArg v hj).trans (hjOf k₂ h₂)))⟩
    refine ⟨T.card, hTcard, v', ρ', P', some iStar, hvalid, hcertA, hcertB,
      fun regs π πt a hregs hagree hb k => ?_⟩
    by_cases hk : k = kStar
    · subst hk
      have hρk : ρ' kStar = iStar := by
        change (if hk : kStar = kStar then iStar else _) = iStar
        simp
      rw [hρk, Config.update, Function.update_self, hkStar, hb]
    · have hρk : ρ' k = ρ (jOf k hk) := by
        change (if hk' : k = kStar then iStar else ρ (jOf k hk')) = _
        simp [hk]
      have hne : ρ (jOf k hk) ≠ iStar := fun h => hiStar (h ▸ hkept_mem k hk)
      rw [hρk, Config.update, Function.update_of_ne hne, hregs, ← hagree, hjOf k hk]
  · have hall : ∀ k, ∃ j, v j = v' k := by
      intro k
      rcases hTmem (v' k) (hv'T k) with h | h
      · have hT : p.2 ∈ T := h ▸ hv'T k
        have hnot : ¬∀ j, v j ≠ p.2 := fun hn => hcase ⟨hT, hn⟩
        push Not at hnot
        obtain ⟨j, hj⟩ := hnot
        exact ⟨j, hj.trans h.symm⟩
      · exact h
    let jOf (k : Fin T.card) : Fin d := Classical.choose (hall k)
    have hjOf : ∀ k, v (jOf k) = v' k := fun k => Classical.choose_spec (hall k)
    let ρ' : Fin T.card ↪ Fin r := ⟨fun k => ρ (jOf k), fun k₁ k₂ hEq => by
      have hj := ρ.injective hEq
      exact hv'inj ((hjOf k₁).symm.trans ((congrArg v hj).trans (hjOf k₂)))⟩
    refine ⟨T.card, hTcard, v', ρ', P', none, hvalid, hcertA, hcertB,
      fun regs π πt a hregs hagree _ k => ?_⟩
    change regs (ρ (jOf k)) = some (πt • v' k)
    rw [hregs, ← hagree, hjOf]

end Shrink

/-! ### The certificate automaton -/

/-- **Syntactic DRA recognizability from bounded dominated reachable sets.** Over an oligomorphic
structure `M` with quantifier-free orbit guards and a finite label set `S`, if one-register
automata `A` and `B` with finite control state sets `Q₁` and `Q₂` recognize `L` and `Lᶜ`, have
register `0` defined along all nonempty words, and satisfy a uniform bound `K₀` on dominated
nonempty reachable sets, then `L` is recognized by a syntactic deterministic register automaton. -/
theorem draRecognizable_of_bounded_dominated_reachable {Sig : ℕ → Type*} {Atom S : Type*}
    [Finite S] {M : RelStructure Sig Atom} (holigo : Oligomorphic M)
    (hguards : QFOrbitGuards M) {Q₁ Q₂ : Type} [Finite Q₁] [Finite Q₂]
    {L : Language (S × Atom)} (A : RegisterAutomaton M S Q₁ 1)
    (B : RegisterAutomaton M S Q₂ 1) (hAL : A.language = L) (hBL : B.language = Lᶜ)
    (hAdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A.reachable w, (c.regs 0).isSome)
    (hBdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ B.reachable w, (c.regs 0).isSome)
    {K₀ : ℕ}
    (hK : ∀ v : List (S × Atom), v ≠ [] → ∃ u : List (S × Atom), u ≠ [] ∧
      A.reachable u ⊆ A.reachable v ∧ B.reachable u ⊆ B.reachable v ∧ reachSize A B u ≤ K₀) :
    IsDRARecognizable M L := by
  classical
  let r : ℕ := max 1 K₀
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  have hK₀r : K₀ ≤ r := Nat.le_max_right _ _
  let OQ : ℕ → Type _ := fun d => MulAction.orbitRel.Quotient (RelAut M) (Fin d → Atom)
  have _ : ∀ d, Finite (OQ d) := fun d => holigo d
  let SS : Type _ := Σ d : Fin (r + 1), OQ d × (Fin d ↪ Fin r) × (Fin d → Set (Q₁ ⊕ Q₂))
  have _ : Finite SS := inferInstance
  let vecS (q : SS) : Fin q.1 → Atom := Quotient.out q.2.1
  let ρS (q : SS) : Fin q.1 ↪ Fin r := q.2.2.1
  let PS (q : SS) : Fin q.1 → Set (Q₁ ⊕ Q₂) := q.2.2.2
  let valid (q : SS) : Prop := CertValid A B (vecS q) (PS q)
  -- One step, packed into an orbit-representative state.
  have hdata : ∀ {d : ℕ} (v : Fin d → Atom) (ρ : Fin d ↪ Fin r)
      (DA₀ : Set (Config Q₁ Atom 1)) (DB₀ : Set (Config Q₂ Atom 1)),
      (∀ c ∈ DA₀, c.regs 0 = none ∨ ∃ j, c.regs 0 = some (v j)) →
      (∀ c ∈ DB₀, c.regs 0 = none ∨ ∃ j, c.regs 0 = some (v j)) →
      ∀ {u : List (S × Atom)}, A.reachable u ⊆ DA₀ → B.reachable u ⊆ DB₀ → ∀ p : S × Atom,
      ∃ x : SS × Option (Fin r) × RelAut M, valid x.1 ∧
        labeledCert Sum.inl (x.2.2 • vecS x.1) (PS x.1) ⊆ A.post DA₀ p ∧
        labeledCert Sum.inr (x.2.2 • vecS x.1) (PS x.1) ⊆ B.post DB₀ p ∧
        ∀ (regs : Fin r → Option Atom) (π πt : RelAut M) (a : Atom),
          (∀ j, regs (ρ j) = some (π • v j)) → (∀ j, πt • v j = π • v j) → πt • p.2 = a →
          ∀ k, Config.update regs x.2.1 a (ρS x.1 k) = some ((πt * x.2.2) • vecS x.1 k) := by
    intro d v ρ DA₀ DB₀ hDA₀ hDB₀ u huA huB p
    obtain ⟨d', hd', v', ρ', P', st, hval, hA', hB', hspec⟩ :=
      exists_shrink_step A B hAdef hBdef hK₀r hK v ρ DA₀ DB₀ hDA₀ hDB₀ huA huB p
    obtain ⟨g, hg⟩ : ∃ g : RelAut M, g • v' = Quotient.out (⟦v'⟧ : OQ d') :=
      Quotient.exact (Quotient.out_eq (⟦v'⟧ : OQ d'))
    have hτ : g⁻¹ • Quotient.out (⟦v'⟧ : OQ d') = v' := by rw [← hg, inv_smul_smul]
    refine ⟨(⟨⟨d', Nat.lt_succ_of_le hd'⟩, ⟦v'⟧, ρ', P'⟩, st, g⁻¹), ?_, ?_, ?_, ?_⟩
    · change CertValid A B (Quotient.out (⟦v'⟧ : OQ d')) P'
      rw [← hg]
      exact hval.smul g
    · change labeledCert Sum.inl (g⁻¹ • Quotient.out (⟦v'⟧ : OQ d')) P' ⊆ _
      rw [hτ]
      exact hA'
    · change labeledCert Sum.inr (g⁻¹ • Quotient.out (⟦v'⟧ : OQ d')) P' ⊆ _
      rw [hτ]
      exact hB'
    · intro regs π πt a hregs hagree hb k
      rw [show (ρS (⟨⟨d', Nat.lt_succ_of_le hd'⟩, ⟦v'⟧, ρ', P'⟩ : SS)) k = ρ' k from rfl,
        hspec regs π πt a hregs hagree hb k]
      congr 1
      change πt • v' k = (πt * g⁻¹) • Quotient.out (⟦v'⟧ : OQ d') k
      rw [mul_smul]
      exact congrArg (πt • ·) (congrFun hτ k).symm
  -- General transitions.
  let Tq (q : SS) : Type _ := MulAction.orbitRel.Quotient (RelAut M) ((Fin q.1 → Atom) × Atom)
  let cls (q : SS) (b : Atom) : Tq q :=
    Quotient.mk (MulAction.orbitRel (RelAut M) ((Fin q.1 → Atom) × Atom)) (vecS q, b)
  have _ : ∀ q, Finite (Tq q) := fun q => holigo.finite_orbitRel_prod q.1
  let Idx : Type _ := Σ q : {q : SS // valid q}, S × {z : Tq q.1 // ∃ b, cls q.1 b = z}
  have _ : Finite Idx := inferInstance
  let bOf (q : SS) (z : {z : Tq q // ∃ b, cls q b = z}) : Atom := Classical.choose z.2
  have hbOf : ∀ q z, cls q (bOf q z) = z.1 := fun q z => Classical.choose_spec z.2
  let guardOf (q : SS) (b : Atom) : QFFormula Sig q.1 :=
    Classical.choose (hguards q.1 (vecS q) b)
  have hguardOf : ∀ q b (reg' : Fin q.1 → Atom) (x' : Atom),
      QFFormula.evalTotal M reg' x' (guardOf q b) ↔
        ∃ π : RelAut M, π • vecS q = reg' ∧ π • b = x' := fun q b =>
    Classical.choose_spec (hguards q.1 (vecS q) b)
  have hcertDef : ∀ (q : SS) {Q : Type} (ι : Q → Q₁ ⊕ Q₂), ∀ c ∈ labeledCert ι (vecS q) (PS q),
      c.regs 0 = none ∨ ∃ j, c.regs 0 = some (vecS q j) := by
    rintro q Q ι c ⟨j, -, hreg⟩
    exact Or.inr ⟨j, by rw [hreg]⟩
  have hgen : ∀ (q : {q : SS // valid q}) (p : S × Atom), _ := fun q p =>
    hdata (vecS q.1) (ρS q.1) _ _ (hcertDef q.1 Sum.inl) (hcertDef q.1 Sum.inr)
      (Classical.choose_spec q.2).1 (Classical.choose_spec q.2).2 p
  let genOf (q : {q : SS // valid q}) (p : S × Atom) : SS × Option (Fin r) × RelAut M :=
    Classical.choose (hgen q p)
  have hgenSpec := fun q p => Classical.choose_spec (hgen q p)
  -- Initial transitions.
  let v₀ : Fin 0 → Atom := fun i => i.elim0
  let ρ₀ : Fin 0 ↪ Fin r := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hini : ∀ p : S × Atom, _ := fun p =>
    hdata v₀ ρ₀ (A.reachable []) (B.reachable [])
      (by rintro c ⟨q₀, -, hr⟩; cases hr; exact Or.inl rfl)
      (by rintro c ⟨q₀, -, hr⟩; cases hr; exact Or.inl rfl) subset_rfl subset_rfl p
  let iniOf (p : S × Atom) : SS × Option (Fin r) × RelAut M := Classical.choose (hini p)
  have hiniSpec := fun p => Classical.choose_spec (hini p)
  let T₀ : Type _ := MulAction.orbitRel.Quotient (RelAut M) ((Fin 0 → Atom) × Atom)
  have _ : Finite T₀ := holigo.finite_orbitRel_prod 0
  let guard₀ (b : Atom) : QFFormula Sig 0 := Classical.choose (hguards 0 v₀ b)
  have hguard₀ : ∀ b (reg' : Fin 0 → Atom) (x' : Atom),
      QFFormula.evalTotal M reg' x' (guard₀ b) ↔ ∃ π : RelAut M, π • v₀ = reg' ∧ π • b = x' :=
    fun b => Classical.choose_spec (hguards 0 v₀ b)
  let mkGen (p : Idx) : TransitionRule (Option SS) S Sig r :=
    ⟨some p.1.1, p.2.1, (guardOf p.1.1 (bOf p.1.1 p.2.2)).rename (ρS p.1.1),
      (genOf p.1 (p.2.1, bOf p.1.1 p.2.2)).2.1, some (genOf p.1 (p.2.1, bOf p.1.1 p.2.2)).1⟩
  let mkIni (p : S × T₀) : TransitionRule (Option SS) S Sig r :=
    ⟨none, p.1, (guard₀ (Quotient.out p.2).2).rename ρ₀,
      (iniOf (p.1, (Quotient.out p.2).2)).2.1, some (iniOf (p.1, (Quotient.out p.2).2)).1⟩
  let D : RegisterAutomaton M S (Option SS) r :=
    { init := {none}
      accept := {x | match x with
        | none => ([] : List (S × Atom)) ∈ L
        | some q => ∃ j q₁, Sum.inl q₁ ∈ PS q j ∧ q₁ ∈ A.accept}
      rules := Set.range mkGen ∪ Set.range mkIni
      rules_finite := (Set.finite_range _).union (Set.finite_range _) }
  have hv₀ : ∀ w : Fin 0 → Atom, w = v₀ := fun w => funext fun i => i.elim0
  have hDdet : D.IsDeterministic := by
    refine ⟨⟨none, rfl, fun _ h => h⟩, ?_⟩
    rintro t₁ (⟨⟨⟨q₁, hq₁⟩, s₁, z₁⟩, rfl⟩ | ⟨⟨s₁, z₁⟩, rfl⟩) t₂
      (⟨⟨⟨q₂, hq₂⟩, s₂, z₂⟩, rfl⟩ | ⟨⟨s₂, z₂⟩, rfl⟩) hsrc hlab hsat
    · have hq : q₁ = q₂ := Option.some.inj hsrc
      subst hq
      change s₁ = s₂ at hlab
      subst hlab
      obtain ⟨reg, x, h1, h2⟩ := hsat
      change QFFormula.evalTotal M reg x ((guardOf q₁ (bOf q₁ z₁)).rename (ρS q₁)) at h1
      change QFFormula.evalTotal M reg x ((guardOf q₁ (bOf q₁ z₂)).rename (ρS q₁)) at h2
      rw [QFFormula.evalTotal_rename] at h1 h2
      obtain ⟨π₁, hv₁, hb₁⟩ := (hguardOf _ _ _ _).mp h1
      obtain ⟨π₂, hv₂, hb₂⟩ := (hguardOf _ _ _ _).mp h2
      have hz : z₁ = z₂ := by
        apply Subtype.ext
        rw [← hbOf q₁ z₁, ← hbOf q₁ z₂]
        apply Quotient.sound
        refine ⟨π₁⁻¹ * π₂, ?_⟩
        change ((π₁⁻¹ * π₂) • vecS q₁, (π₁⁻¹ * π₂) • bOf q₁ z₂) = (vecS q₁, bOf q₁ z₁)
        rw [mul_smul, mul_smul, hv₂, hb₂, ← hv₁, ← hb₁, inv_smul_smul, inv_smul_smul]
      subst hz
      exact ⟨rfl, rfl⟩
    · cases hsrc
    · cases hsrc
    · change s₁ = s₂ at hlab
      subst hlab
      obtain ⟨reg, x, h1, h2⟩ := hsat
      change QFFormula.evalTotal M reg x ((guard₀ (Quotient.out z₁).2).rename ρ₀) at h1
      change QFFormula.evalTotal M reg x ((guard₀ (Quotient.out z₂).2).rename ρ₀) at h2
      rw [QFFormula.evalTotal_rename] at h1 h2
      obtain ⟨π₁, -, hb₁⟩ := (hguard₀ _ _ _).mp h1
      obtain ⟨π₂, -, hb₂⟩ := (hguard₀ _ _ _).mp h2
      have hrep : ∀ z : T₀, z = Quotient.mk _ (v₀, (Quotient.out z).2) := fun z => by
        conv_lhs => rw [← Quotient.out_eq z]
        exact congrArg (Quotient.mk _) (Prod.ext (hv₀ _) rfl)
      have hz : z₁ = z₂ := by
        rw [hrep z₁, hrep z₂]
        apply Quotient.sound
        refine ⟨π₁⁻¹ * π₂, Prod.ext (hv₀ _) ?_⟩
        change (π₁⁻¹ * π₂) • (Quotient.out z₂).2 = (Quotient.out z₁).2
        rw [mul_smul, hb₂, ← hb₁, inv_smul_smul]
      subst hz
      exact ⟨rfl, rfl⟩
  have hinv : ∀ w : List (S × Atom), ∃ c ∈ D.reachable w,
      (w = [] ∧ c = Config.init none) ∨
      ∃ q : SS, c.state = some q ∧ valid q ∧ ∃ π : RelAut M,
        (∀ j, c.regs (ρS q j) = some (π • vecS q j)) ∧
        labeledCert Sum.inl (π • vecS q) (PS q) ⊆ A.reachable w ∧
        labeledCert Sum.inr (π • vecS q) (PS q) ⊆ B.reachable w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨Config.init none, ⟨none, rfl, .nil _⟩, Or.inl ⟨rfl, rfl⟩⟩
    | append_singleton w p ih =>
      obtain ⟨c, ⟨q₀, hq₀, hrun⟩, hc⟩ := ih
      rcases p with ⟨s, a⟩
      rcases hc with ⟨rfl, rfl⟩ | ⟨q, hcq, hqv, π, hregs, hcA, hcB⟩
      · -- Initial step.
        let z : T₀ := Quotient.mk _ (v₀, a)
        let b : Atom := (Quotient.out z).2
        obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq z)
        have hgb : g • a = b := congrArg Prod.snd hg
        let πt : RelAut M := g⁻¹
        have hπt_b : πt • b = a := by
          change g⁻¹ • b = a
          rw [← hgb, inv_smul_smul]
        let x := iniOf (s, b)
        obtain ⟨hxv, hxA, hxB, hxreg⟩ := hiniSpec (s, b)
        let t := mkIni (s, z)
        have ht : t ∈ D.rules := Or.inr ⟨(s, z), rfl⟩
        have hguard : QFFormula.evalPartial M (Config.init none : Config (Option SS) Atom r).regs
            a t.guard := by
          refine ⟨fun i hi => ?_, ?_⟩
          · obtain ⟨j, -, -⟩ := Finset.mem_image.mp (QFFormula.usedRegs_rename_subset _ _ hi)
            exact j.elim0
          · change QFFormula.evalTotal M _ a ((guard₀ b).rename ρ₀)
            rw [QFFormula.evalTotal_rename]
            exact (hguard₀ b _ a).mpr ⟨πt, funext fun i => i.elim0, hπt_b⟩
        let c' : Config (Option SS) Atom r :=
          ⟨t.dst, Config.update (Config.init none : Config (Option SS) Atom r).regs t.store a⟩
        have hstep : D.Step (Config.init none) (s, a) c' := ⟨t, ht, rfl, rfl, rfl, hguard, rfl⟩
        have hlet : actLetter πt (s, b) = (s, a) := by simp [actLetter, hπt_b]
        have hnil : ∀ {Q : Type} (C : RegisterAutomaton M S Q 1),
            ∀ c ∈ C.reachable [], πt • c ∈ C.reachable [] := by
          intro Q C c hc
          have h := C.reachable_actWord πt []
          rw [actWord_nil] at h
          rw [h]
          exact Set.smul_mem_smul_set hc
        refine ⟨c', ⟨q₀, hq₀, hrun.append (.cons hstep (.nil c'))⟩, Or.inr
          ⟨x.1, rfl, hxv, πt * x.2.2, fun k => hxreg _ 1 πt a (fun j => j.elim0)
            (fun j => j.elim0) hπt_b k, ?_, ?_⟩⟩
        · have h := labeledCert_subset_reachable_append A hxA (hnil A)
          rwa [hlet] at h
        · have h := labeledCert_subset_reachable_append B hxB (hnil B)
          rwa [hlet] at h
      · -- General step.
        let zz : {z : Tq q // ∃ b, cls q b = z} := ⟨cls q (π⁻¹ • a), π⁻¹ • a, rfl⟩
        let b : Atom := bOf q zz
        obtain ⟨g, hg⟩ := Quotient.exact (hbOf q zz)
        have hgv : g • vecS q = vecS q := congrArg Prod.fst hg
        have hgb : g • (π⁻¹ • a) = b := congrArg Prod.snd hg
        let πt : RelAut M := π * g⁻¹
        have hπt_vec : ∀ j, πt • vecS q j = π • vecS q j := by
          intro j
          have hj : g • vecS q j = vecS q j := congrFun hgv j
          change π • (g⁻¹ • vecS q j) = π • vecS q j
          rw [inv_smul_eq_iff.mpr hj.symm]
        have hπt_b : πt • b = a := by
          change π • (g⁻¹ • b) = a
          rw [← hgb, inv_smul_smul, smul_inv_smul]
        let qq : {q : SS // valid q} := ⟨q, hqv⟩
        obtain ⟨hxv, hxA, hxB, hxreg⟩ := hgenSpec qq (s, b)
        let pidx : Idx := ⟨qq, s, zz⟩
        let t := mkGen pidx
        have ht : t ∈ D.rules := Or.inl ⟨pidx, rfl⟩
        have hguard : QFFormula.evalPartial M c.regs a t.guard := by
          refine ⟨fun i hi => ?_, ?_⟩
          · obtain ⟨j, -, rfl⟩ :=
              Finset.mem_image.mp (QFFormula.usedRegs_rename_subset _ _ hi)
            rw [hregs j]
            rfl
          · change QFFormula.evalTotal M (fun i => (c.regs i).getD a) a
              ((guardOf q b).rename (ρS q))
            rw [QFFormula.evalTotal_rename]
            have hcomp : ((fun i => (c.regs i).getD a) ∘ ρS q) = π • vecS q := by
              funext j
              change (c.regs (ρS q j)).getD a = π • vecS q j
              rw [hregs j]
              rfl
            rw [hcomp]
            exact (hguardOf q b _ _).mpr ⟨πt, funext hπt_vec, hπt_b⟩
        let c' : Config (Option SS) Atom r := ⟨t.dst, Config.update c.regs t.store a⟩
        have hstep : D.Step c (s, a) c' := ⟨t, ht, hcq.symm, rfl, rfl, hguard, rfl⟩
        have hlet : actLetter πt (s, b) = (s, a) := by simp [actLetter, hπt_b]
        have hπtv : πt • vecS q = π • vecS q := funext hπt_vec
        have hbase : ∀ {Q : Type} (ι : Q → Q₁ ⊕ Q₂) (C : RegisterAutomaton M S Q 1),
            labeledCert ι (π • vecS q) (PS q) ⊆ C.reachable w →
            ∀ c₀ ∈ labeledCert ι (vecS q) (PS q), πt • c₀ ∈ C.reachable w := by
          intro Q ι C hsub c₀ hc₀
          have h := smul_mem_labeledCert hc₀ πt
          rw [hπtv] at h
          exact hsub h
        refine ⟨c', ⟨q₀, hq₀, hrun.append (.cons hstep (.nil c'))⟩, Or.inr
          ⟨(genOf qq (s, b)).1, rfl, hxv, πt * (genOf qq (s, b)).2.2,
            fun k => hxreg c.regs π πt a hregs hπt_vec hπt_b k, ?_, ?_⟩⟩
        · have h := labeledCert_subset_reachable_append A hxA (hbase Sum.inl A hcA)
          rwa [hlet] at h
        · have h := labeledCert_subset_reachable_append B hxB (hbase Sum.inr B hcB)
          rwa [hlet] at h
  have hDlang : D.language = L := by
    ext w
    obtain ⟨c, hc, hcase⟩ := hinv w
    have hmem : w ∈ D.language ↔ c.state ∈ D.accept :=
      ⟨fun ⟨c', hc', hacc⟩ =>
        (RegisterAutomaton.reachable_subsingleton_of_isDeterministic hDdet w hc' hc) ▸ hacc,
        fun h => ⟨c, hc, h⟩⟩
    rw [hmem]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨q, hcq, hqv, π, -, hcA, hcB⟩
    · exact Iff.rfl
    · rw [hcq]
      obtain ⟨u, huA, huB⟩ := hqv
      have hcert : IsCertificate A B w (labeledCert Sum.inl (π • vecS q) (PS q))
          (labeledCert Sum.inr (π • vecS q) (PS q)) :=
        ⟨hcA, hcB, actWord π u, reachable_actWord_subset_labeledCert A huA π,
          reachable_actWord_subset_labeledCert B huB π⟩
      rw [hcert.mem_iff hAL hBL]
      change (∃ j q₁, Sum.inl q₁ ∈ PS q j ∧ q₁ ∈ A.accept) ↔ _
      constructor
      · rintro ⟨j, q₁, hj, hacc⟩
        exact ⟨⟨q₁, fun _ => some ((π • vecS q) j)⟩, ⟨j, hj, rfl⟩, hacc⟩
      · rintro ⟨c', ⟨j, hj, -⟩, hacc⟩
        exact ⟨j, c'.state, hj, hacc⟩
  rw [← hDlang]
  exact isDRARecognizable_of_finite hr_pos D hDdet

/-- **One-register deterministic collapse under quantifier-free orbit guards.** Over a relational
structure that is oligomorphic, admits WQO and has quantifier-free orbit guards, if a data language
over `S × Atom`, `S` finite, and its complement are both recognized by one-register
nondeterministic register automata, then both are recognized by syntactic deterministic register
automata.

Source: B. Klin, S. Lasota and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
Deterministic, for Data Languages* (FoSSaCS 2021), Theorem 2, which does not assume
quantifier-free orbit guards. -/
theorem oneNra_and_coOneNra_imp_dra_of_qfOrbitGuards
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (hwqo : AdmitsWQO M) (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ := by
  obtain ⟨Q₁, hQ₁, A₀, hAL₀⟩ := hL
  obtain ⟨Q₂, hQ₂, B₀, hBL₀⟩ := hLc
  obtain ⟨A, hAA₀, hAdef⟩ := exists_immediateUpdate_oneNRA A₀
  obtain ⟨B, hBB₀, hBdef⟩ := exists_immediateUpdate_oneNRA B₀
  obtain ⟨K₀, hK⟩ := exists_bounded_dominated_reachable hwqo A B hAdef hBdef
  have h := draRecognizable_of_bounded_dominated_reachable holigo hguards A B
    (hAA₀.trans hAL₀) (hBB₀.trans hBL₀) hAdef hBdef hK
  exact ⟨h, h.compl⟩

end Cslib.Automata.Register
