/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.OneRegisterWQO

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Order.Monotone.Basic

/-!
# Positive snapshot certificates for `NRA ∩ co-NRA`

This module isolates the combinatorial core of Section 8 of Klin, Lasota, and Toruńczyk
(FoSSaCS 2021) in a form aimed at a finite-syntax (register automaton) version of Theorem 2.

Let `A` and `B` be nondeterministic register automata recognizing a data language `L` and its
complement. The proof of the Claim in Section 8 only uses *inclusion* of reachable configurations,
not equality of snapshot labels; we record this as `nerodeRel_of_reachable_subset`, valid for any
number of registers and any relational structure.

A *certificate* for a word `v` is a pair of configuration sets `(Dᴬ, Dᴮ)` lying inside the
configurations reachable along `v` and containing the configurations reachable along some word.
Certificates decide membership (`IsCertificate.mem_iff`), are propagated by the one-step
successor operation (`IsCertificate.post`), and may be shrunk to any smaller pair that still
contains the reachable configurations of some word (`IsCertificate.shrink`).

For one-register automata (normalized so that nonempty words fill the register) over a structure
admitting WQO, every word has a certificate of bounded size: `exists_bounded_dominated_reachable`
shows that the reachable configurations of every nonempty word contain those of a nonempty word
with at most `K` reachable configurations, for one `K` depending only on `A` and `B`. The proof
takes a sequence of minimal dominated snapshots of strictly increasing sizes and applies WQO.

## Main results

* `nerodeRel_of_reachable_subset`: positive snapshot domination implies Nerode equivalence.
* `IsCertificate.post`, `IsCertificate.shrink`, `IsCertificate.mem_iff`: certificate calculus.
* `exists_bounded_dominated_reachable`, `exists_bounded_certificate`: bounded certificates over
  atoms admitting WQO.
* `exists_bounded_certificates_of_oneNra`: the same, starting from `1-NRA` recognizability of `L`
  and `Lᶜ`.

## Scope

A deterministic register automaton built from certificates stores the atoms of a bounded
certificate in its registers and, after each step, must choose which atoms of the successor
certificate `post` to keep, as a function of its control state and of the quantifier-free type of
the stored atoms and the input atom. The results here give, for every step, *some* bounded
certificate; they do not give a choice depending only on that quantifier-free data, so they do not
by themselves yield a syntactic deterministic automaton. The missing step is a *uniform shrinking*
statement: for some bound `K'`, there is a map from (labeled certificate pattern of size at most
`K'`, quantifier-free type of its atoms together with the input atom) to index sets of size at most
`K'` such that, for every word `v`, every certificate for `v` with that pattern, and every input
letter of that type, the configurations of `post` on the selected atoms still contain the reachable
configurations of some word. When quantifier-free types determine orbits, such a map can be chosen
orbit by orbit; without that, it is not established here.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 2 and Section 8.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Successor sets -/

namespace RegisterAutomaton

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- The configurations reachable in one step along `p` from some configuration in `D`. -/
def post (A : RegisterAutomaton M S Q r) (D : Set (Config Q Atom r)) (p : S × Atom) :
    Set (Config Q Atom r) :=
  {c' | ∃ c ∈ D, A.Step c p c'}

theorem post_mono (A : RegisterAutomaton M S Q r) {D D' : Set (Config Q Atom r)} (h : D ⊆ D')
    (p : S × Atom) : A.post D p ⊆ A.post D' p :=
  fun _ ⟨c, hc, hs⟩ => ⟨c, h hc, hs⟩

/-- Reachable configurations along `w ++ [p]` are the successors of those along `w`. -/
theorem reachable_append_singleton (A : RegisterAutomaton M S Q r) (w : List (S × Atom))
    (p : S × Atom) : A.reachable (w ++ [p]) = A.post (A.reachable w) p := by
  ext c'
  constructor
  · rintro ⟨q₀, hq₀, hr⟩
    obtain ⟨c, h₁, h₂⟩ := run_append_iff.mp hr
    cases h₂ with
    | cons hs hnil =>
      cases hnil
      exact ⟨c, ⟨q₀, hq₀, h₁⟩, hs⟩
  · rintro ⟨c, ⟨q₀, hq₀, h₁⟩, hs⟩
    exact ⟨q₀, hq₀, h₁.append (.cons hs (.nil _))⟩

end RegisterAutomaton

/-! ### Positive snapshot domination -/

section Certificates

variable {Sig : ℕ → Type*} {Atom S Q₁ Q₂ : Type*} {M : RelStructure Sig Atom} {r₁ r₂ : ℕ}

/-- **Positive snapshot domination** (the step in the proof of the Claim of Section 8 showing that
inclusion of reachable configurations gives `U_{u'} = U_v`; stated here for any number of registers
and any relational structure): if `A` recognizes `L` and `B` recognizes `Lᶜ`, and the
configurations reachable along `u` in both automata are among those reachable along `v`, then `u`
and `v` are Myhill–Nerode equivalent. -/
theorem nerodeRel_of_reachable_subset {L : Language (S × Atom)}
    {A : RegisterAutomaton M S Q₁ r₁} {B : RegisterAutomaton M S Q₂ r₂}
    (hA : A.language = L) (hB : B.language = Lᶜ) {u v : List (S × Atom)}
    (hAuv : A.reachable u ⊆ A.reachable v) (hBuv : B.reachable u ⊆ B.reachable v) :
    nerodeRel L u v := by
  have hmemA : ∀ (w z : List (S × Atom)), w ++ z ∈ A.language ↔
      ∃ c ∈ A.reachable w, z ∈ A.configLang c := by
    intro w z
    have hq := congrArg (z ∈ ·) (A.leftQuotient_language w)
    change (w ++ z ∈ A.language) =
      (z ∈ ⋃ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom)))) at hq
    rw [hq]
    exact ⟨fun h => let ⟨c, hc, hz⟩ := Set.mem_iUnion₂.mp h; ⟨c, hc, hz⟩,
      fun ⟨c, hc, hz⟩ => Set.mem_iUnion₂.mpr ⟨c, hc, hz⟩⟩
  have hmemB : ∀ (w z : List (S × Atom)), w ++ z ∈ B.language ↔
      ∃ c ∈ B.reachable w, z ∈ B.configLang c := by
    intro w z
    have hq := congrArg (z ∈ ·) (B.leftQuotient_language w)
    change (w ++ z ∈ B.language) =
      (z ∈ ⋃ c ∈ B.reachable w, (B.configLang c : Set (List (S × Atom)))) at hq
    rw [hq]
    exact ⟨fun h => let ⟨c, hc, hz⟩ := Set.mem_iUnion₂.mp h; ⟨c, hc, hz⟩,
      fun ⟨c, hc, hz⟩ => Set.mem_iUnion₂.mpr ⟨c, hc, hz⟩⟩
  rw [nerodeRel_iff]
  intro z
  constructor
  · intro hzu
    rw [← hA] at hzu ⊢
    obtain ⟨c, hc, hz⟩ := (hmemA u z).mp hzu
    exact (hmemA v z).mpr ⟨c, hAuv hc, hz⟩
  · intro hzv
    by_contra hnot
    have hzu : u ++ z ∈ B.language := hB.symm ▸ hnot
    obtain ⟨c, hc, hz⟩ := (hmemB u z).mp hzu
    have hzvB : v ++ z ∈ B.language := (hmemB v z).mpr ⟨c, hBuv hc, hz⟩
    rw [hB] at hzvB
    exact hzvB hzv

/-- A *certificate* for `v`: configuration sets of `A` and `B` reachable along `v` that contain
all configurations reachable along some word `u`. -/
structure IsCertificate (A : RegisterAutomaton M S Q₁ r₁) (B : RegisterAutomaton M S Q₂ r₂)
    (v : List (S × Atom)) (DA : Set (Config Q₁ Atom r₁)) (DB : Set (Config Q₂ Atom r₂)) :
    Prop where
  /-- The `A`-part consists of configurations reachable along `v`. -/
  subset_left : DA ⊆ A.reachable v
  /-- The `B`-part consists of configurations reachable along `v`. -/
  subset_right : DB ⊆ B.reachable v
  /-- The certificate contains the reachable configurations of some word. -/
  dominates : ∃ u, A.reachable u ⊆ DA ∧ B.reachable u ⊆ DB

namespace IsCertificate

variable {A : RegisterAutomaton M S Q₁ r₁} {B : RegisterAutomaton M S Q₂ r₂}
  {v : List (S × Atom)} {DA : Set (Config Q₁ Atom r₁)} {DB : Set (Config Q₂ Atom r₂)}

/-- The full reachable sets form a certificate. -/
theorem reachable (A : RegisterAutomaton M S Q₁ r₁) (B : RegisterAutomaton M S Q₂ r₂)
    (v : List (S × Atom)) : IsCertificate A B v (A.reachable v) (B.reachable v) :=
  ⟨subset_rfl, subset_rfl, v, subset_rfl, subset_rfl⟩

/-- A certificate `(DA, DB)` for `v` gives the certificate `(A.post DA p, B.post DB p)` for
`v ++ [p]`. -/
theorem post (h : IsCertificate A B v DA DB) (p : S × Atom) :
    IsCertificate A B (v ++ [p]) (A.post DA p) (B.post DB p) := by
  obtain ⟨u, hu₁, hu₂⟩ := h.dominates
  refine ⟨?_, ?_, u ++ [p], ?_, ?_⟩
  · rw [A.reachable_append_singleton]
    exact A.post_mono h.subset_left p
  · rw [B.reachable_append_singleton]
    exact B.post_mono h.subset_right p
  · rw [A.reachable_append_singleton]
    exact A.post_mono hu₁ p
  · rw [B.reachable_append_singleton]
    exact B.post_mono hu₂ p

/-- A certificate may be shrunk to any smaller pair still containing the reachable
configurations of some word. -/
theorem shrink (h : IsCertificate A B v DA DB) {DA' : Set (Config Q₁ Atom r₁)}
    {DB' : Set (Config Q₂ Atom r₂)} (hA' : DA' ⊆ DA) (hB' : DB' ⊆ DB) {u : List (S × Atom)}
    (hu₁ : A.reachable u ⊆ DA') (hu₂ : B.reachable u ⊆ DB') : IsCertificate A B v DA' DB' :=
  ⟨hA'.trans h.subset_left, hB'.trans h.subset_right, u, hu₁, hu₂⟩

/-- If `A` recognizes `L` and `B` recognizes `Lᶜ`, then the word `u` dominated by a certificate for
`v` is Myhill–Nerode equivalent to `v`. -/
theorem exists_nerodeRel {L : Language (S × Atom)} (hA : A.language = L) (hB : B.language = Lᶜ)
    (h : IsCertificate A B v DA DB) :
    ∃ u, A.reachable u ⊆ DA ∧ B.reachable u ⊆ DB ∧ nerodeRel L u v := by
  obtain ⟨u, hu₁, hu₂⟩ := h.dominates
  exact ⟨u, hu₁, hu₂,
    nerodeRel_of_reachable_subset hA hB (hu₁.trans h.subset_left) (hu₂.trans h.subset_right)⟩

/-- **Certificates decide membership.** If `A` recognizes `L` and `B` recognizes `Lᶜ`, then `v ∈ L`
iff the `A`-part of a certificate for `v` contains an accepting configuration. -/
theorem mem_iff {L : Language (S × Atom)} (hA : A.language = L) (hB : B.language = Lᶜ)
    (h : IsCertificate A B v DA DB) : v ∈ L ↔ ∃ c ∈ DA, c.state ∈ A.accept := by
  obtain ⟨u, hu₁, -, huv⟩ := h.exists_nerodeRel hA hB
  constructor
  · intro hv
    have hu : u ∈ L := by
      have := (nerodeRel_iff.mp huv) []
      rw [List.append_nil, List.append_nil] at this
      exact this.mpr hv
    rw [← hA] at hu
    obtain ⟨c, hc, hacc⟩ := hu
    exact ⟨c, hu₁ hc, hacc⟩
  · rintro ⟨c, hc, hacc⟩
    rw [← hA]
    exact ⟨c, h.subset_left hc, hacc⟩

/-- **Certificates decide non-membership.** If `A` recognizes `L` and `B` recognizes `Lᶜ`, then
`v ∉ L` iff the `B`-part of a certificate for `v` contains an accepting configuration. -/
theorem not_mem_iff {L : Language (S × Atom)} (hA : A.language = L) (hB : B.language = Lᶜ)
    (h : IsCertificate A B v DA DB) : v ∉ L ↔ ∃ c ∈ DB, c.state ∈ B.accept := by
  obtain ⟨u, -, hu₂, huv⟩ := h.exists_nerodeRel hA hB
  constructor
  · intro hv
    have hu : u ∉ L := by
      have := (nerodeRel_iff.mp huv) []
      rw [List.append_nil, List.append_nil] at this
      exact fun hu => hv (this.mp hu)
    have hu' : u ∈ B.language := hB.symm ▸ hu
    obtain ⟨c, hc, hacc⟩ := hu'
    exact ⟨c, hu₂ hc, hacc⟩
  · rintro ⟨c, hc, hacc⟩
    have hvB : v ∈ B.language := ⟨c, h.subset_right hc, hacc⟩
    rw [hB] at hvB
    exact hvB

end IsCertificate

end Certificates

/-! ### Bounded certificates for one-register automata over atoms admitting WQO -/

section Bounded

variable {Sig : ℕ → Type*} {Atom S : Type*} {M : RelStructure Sig Atom} {Q₁ Q₂ : Type}
  [Finite Q₁] [Finite Q₂]

/-- The labeled snapshot of a word for a pair of one-register automata: the atoms stored in
reachable configurations, each labeled by the set of states it is stored with. -/
noncomputable def snapshot (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1)
    (w : List (S × Atom)) : LabeledSubstructure Atom (Set (Q₁ ⊕ Q₂)) := by
  classical
  exact
    { carrier := ((A.reachable_finite w).toFinset.biUnion fun c => (c.regs 0).toFinset) ∪
        ((B.reachable_finite w).toFinset.biUnion fun c => (c.regs 0).toFinset)
      label := fun a => {x | match x with
        | .inl q => (⟨q, fun _ => some a.1⟩ : Config Q₁ Atom 1) ∈ A.reachable w
        | .inr q => (⟨q, fun _ => some a.1⟩ : Config Q₂ Atom 1) ∈ B.reachable w} }

private theorem fin1_funext' {α : Type*} {f g : Fin 1 → α} (h : f 0 = g 0) : f = g := by
  funext i
  rw [Fin.eq_zero i]
  exact h

/-- The number of reachable configurations of both automata along `w`. -/
noncomputable def reachSize (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1)
    (w : List (S × Atom)) : ℕ :=
  (A.reachable w).ncard + (B.reachable w).ncard

omit [Finite Q₁] [Finite Q₂] in
theorem reachSize_actWord (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1)
    (π : RelAut M) (w : List (S × Atom)) : reachSize A B (actWord π w) = reachSize A B w := by
  unfold reachSize
  rw [A.reachable_actWord, B.reachable_actWord, ← Set.image_smul, ← Set.image_smul,
    Set.ncard_image_of_injective _ (MulAction.injective π),
    Set.ncard_image_of_injective _ (MulAction.injective π)]

/-- An embedding of snapshots `snapshot u ≼ snapshot v` (for nonempty `u`, with the register of
every configuration reachable along a nonempty word defined) yields an automorphism `π` with the
reachable configurations along `π • u` among those along `v`. -/
theorem reachable_subset_of_embeds (A : RegisterAutomaton M S Q₁ 1)
    (B : RegisterAutomaton M S Q₂ 1)
    (hAdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A.reachable w, (c.regs 0).isSome)
    (hBdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ B.reachable w, (c.regs 0).isSome)
    {u v : List (S × Atom)} (hu : u ≠ [])
    (hemb : Embeds (G := RelAut M) (snapshot A B u) (snapshot A B v)) :
    ∃ π : RelAut M, A.reachable (actWord π u) ⊆ A.reachable v ∧
      B.reachable (actWord π u) ⊆ B.reachable v := by
  classical
  obtain ⟨π, hmap, hlab⟩ := hemb
  refine ⟨π, ?_, ?_⟩
  · intro c hc
    have hcin : π⁻¹ • c ∈ A.reachable u := by
      rw [A.reachable_actWord π u, Set.mem_smul_set_iff_inv_smul_mem] at hc
      exact hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hAdef u hu (π⁻¹ • c) hcin)
    have ha_mem : a ∈ (snapshot A B u).carrier := by
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨π⁻¹ • c,
        (A.reachable_finite u).mem_toFinset.mpr hcin, by simp [ha]⟩)
    have hq_in : (Sum.inl c.state : Q₁ ⊕ Q₂) ∈ (snapshot A B u).label ⟨a, ha_mem⟩ := by
      have hEq : π⁻¹ • c = ⟨c.state, fun _ => some a⟩ := Config.ext rfl (fin1_funext' ha)
      change (⟨c.state, fun _ => some a⟩ : Config Q₁ Atom 1) ∈ A.reachable u
      exact hEq ▸ hcin
    rw [hlab a ha_mem] at hq_in
    have hv_mem : (⟨c.state, fun _ => some (π • a)⟩ : Config Q₁ Atom 1) ∈ A.reachable v :=
      hq_in
    have hc_eq : c = ⟨c.state, fun _ => some (π • a)⟩ := by
      refine Config.ext rfl (fin1_funext' ?_)
      have h0 : Option.map (π⁻¹ • ·) (c.regs 0) = some a := ha
      cases hc0 : c.regs 0 with
      | none => simp [hc0] at h0
      | some b =>
        simp only [hc0, Option.map_some, Option.some.injEq] at h0
        rw [← h0, smul_inv_smul]
    exact hc_eq.symm ▸ hv_mem
  · intro c hc
    have hcin : π⁻¹ • c ∈ B.reachable u := by
      rw [B.reachable_actWord π u, Set.mem_smul_set_iff_inv_smul_mem] at hc
      exact hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hBdef u hu (π⁻¹ • c) hcin)
    have ha_mem : a ∈ (snapshot A B u).carrier := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨π⁻¹ • c,
        (B.reachable_finite u).mem_toFinset.mpr hcin, by simp [ha]⟩)
    have hq_in : (Sum.inr c.state : Q₁ ⊕ Q₂) ∈ (snapshot A B u).label ⟨a, ha_mem⟩ := by
      have hEq : π⁻¹ • c = ⟨c.state, fun _ => some a⟩ := Config.ext rfl (fin1_funext' ha)
      change (⟨c.state, fun _ => some a⟩ : Config Q₂ Atom 1) ∈ B.reachable u
      exact hEq ▸ hcin
    rw [hlab a ha_mem] at hq_in
    have hv_mem : (⟨c.state, fun _ => some (π • a)⟩ : Config Q₂ Atom 1) ∈ B.reachable v :=
      hq_in
    have hc_eq : c = ⟨c.state, fun _ => some (π • a)⟩ := by
      refine Config.ext rfl (fin1_funext' ?_)
      have h0 : Option.map (π⁻¹ • ·) (c.regs 0) = some a := ha
      cases hc0 : c.regs 0 with
      | none => simp [hc0] at h0
      | some b =>
        simp only [hc0, Option.map_some, Option.some.injEq] at h0
        rw [← h0, smul_inv_smul]
    exact hc_eq.symm ▸ hv_mem

/-- **Bounded dominated snapshots** (WQO): for one-register automata `A`, `B` whose registers are
defined along nonempty words, over a structure admitting WQO, there is `K` such that the reachable
configurations of every nonempty word `v` contain those of a nonempty word `u` with at most `K`
reachable configurations. -/
theorem exists_bounded_dominated_reachable (hwqo : AdmitsWQO M)
    (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1)
    (hAdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A.reachable w, (c.regs 0).isSome)
    (hBdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ B.reachable w, (c.regs 0).isSome) :
    ∃ K : ℕ, ∀ v : List (S × Atom), v ≠ [] → ∃ u : List (S × Atom), u ≠ [] ∧
      A.reachable u ⊆ A.reachable v ∧ B.reachable u ⊆ B.reachable v ∧ reachSize A B u ≤ K := by
  classical
  by_contra hcon
  push Not at hcon
  -- `hcon K` gives a nonempty word all of whose dominated nonempty words exceed size `K`.
  choose f hf_ne hf_big using hcon
  let P (v : List (S × Atom)) (n : ℕ) : Prop := ∃ u : List (S × Atom), u ≠ [] ∧
    A.reachable u ⊆ A.reachable v ∧ B.reachable u ⊆ B.reachable v ∧ reachSize A B u = n
  have hP : ∀ K, ∃ n, P (f K) n := fun K =>
    ⟨reachSize A B (f K), f K, hf_ne K, subset_rfl, subset_rfl, rfl⟩
  let minSz (K : ℕ) : ℕ := Nat.find (hP K)
  have hminSz_spec : ∀ K, P (f K) (minSz K) := fun K => Nat.find_spec (hP K)
  have hminSz_le : ∀ K (u : List (S × Atom)), u ≠ [] → A.reachable u ⊆ A.reachable (f K) →
      B.reachable u ⊆ B.reachable (f K) → minSz K ≤ reachSize A B u := fun K u hu h₁ h₂ =>
    Nat.find_min' (hP K) ⟨u, hu, h₁, h₂, rfl⟩
  have hminSz_gt : ∀ K, K < minSz K := fun K => by
    obtain ⟨u, hu, h₁, h₂, hsz⟩ := hminSz_spec K
    rw [← hsz]
    exact hf_big K u hu h₁ h₂
  -- Iterate: `idx (k + 1) = minSz (idx k)`, so the minimal sizes strictly increase.
  let idx : ℕ → ℕ := fun k => Nat.rec 0 (fun _ n => minSz n) k
  have hidx_succ : ∀ k, idx (k + 1) = minSz (idx k) := fun _ => rfl
  let m : ℕ → List (S × Atom) := fun k => Classical.choose (hminSz_spec (idx k))
  have hm : ∀ k, m k ≠ [] ∧ A.reachable (m k) ⊆ A.reachable (f (idx k)) ∧
      B.reachable (m k) ⊆ B.reachable (f (idx k)) ∧ reachSize A B (m k) = idx (k + 1) :=
    fun k => Classical.choose_spec (hminSz_spec (idx k))
  have hmono : StrictMono fun k => reachSize A B (m k) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change reachSize A B (m k) < reachSize A B (m (k + 1))
    rw [(hm k).2.2.2, (hm (k + 1)).2.2.2, hidx_succ (k + 1)]
    exact hminSz_gt _
  obtain ⟨i, j, hij, hemb⟩ := hwqo (Set (Q₁ ⊕ Q₂)) (fun k => snapshot A B (m k))
  obtain ⟨π, hπA, hπB⟩ := reachable_subset_of_embeds A B hAdef hBdef (hm i).1 hemb
  have hle := hminSz_le (idx j) (actWord π (m i))
    (fun h => (hm i).1 (by simpa [actWord] using h))
    (hπA.trans (hm j).2.1) (hπB.trans (hm j).2.2.1)
  rw [reachSize_actWord, ← hidx_succ, ← (hm j).2.2.2] at hle
  exact absurd (hmono hij) (not_lt_of_ge hle)

/-- **Bounded certificates**: under the hypotheses of `exists_bounded_dominated_reachable`, every
nonempty word has a certificate whose two parts are the reachable sets of one nonempty word with at
most `K` reachable configurations in total. -/
theorem exists_bounded_certificate (hwqo : AdmitsWQO M)
    (A : RegisterAutomaton M S Q₁ 1) (B : RegisterAutomaton M S Q₂ 1)
    (hAdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ A.reachable w, (c.regs 0).isSome)
    (hBdef : ∀ w : List (S × Atom), w ≠ [] → ∀ c ∈ B.reachable w, (c.regs 0).isSome) :
    ∃ K : ℕ, ∀ v : List (S × Atom), v ≠ [] → ∃ u : List (S × Atom), u ≠ [] ∧
      IsCertificate A B v (A.reachable u) (B.reachable u) ∧ reachSize A B u ≤ K := by
  obtain ⟨K, hK⟩ := exists_bounded_dominated_reachable hwqo A B hAdef hBdef
  refine ⟨K, fun v hv => ?_⟩
  obtain ⟨u, hu, h₁, h₂, hsz⟩ := hK v hv
  exact ⟨u, hu, ⟨h₁, h₂, u, subset_rfl, subset_rfl⟩, hsz⟩

end Bounded

/-- **Bounded certificates for `1-NRA ∩ co-1-NRA`** over atoms admitting WQO: if `L` and `Lᶜ` are
recognized by one-register nondeterministic automata, then there are one-register automata `A` and
`B` for `L` and `Lᶜ` and a bound `K` such that every nonempty word `v` has a certificate given by
the reachable configurations of a nonempty word with at most `K` reachable configurations. -/
theorem exists_bounded_certificates_of_oneNra {Sig : ℕ → Type*} {Atom S : Type*}
    {M : RelStructure Sig Atom} (hwqo : AdmitsWQO M) {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    ∃ (Q₁ Q₂ : Type) (_ : Finite Q₁) (_ : Finite Q₂) (A : RegisterAutomaton M S Q₁ 1)
      (B : RegisterAutomaton M S Q₂ 1) (K : ℕ), A.language = L ∧ B.language = Lᶜ ∧
      ∀ v : List (S × Atom), v ≠ [] → ∃ u : List (S × Atom), u ≠ [] ∧
        IsCertificate A B v (A.reachable u) (B.reachable u) ∧ reachSize A B u ≤ K := by
  obtain ⟨Q₁, hQ₁, A₀, hAL₀⟩ := hL
  obtain ⟨Q₂, hQ₂, B₀, hBL₀⟩ := hLc
  obtain ⟨A, hAA₀, hAdef⟩ := exists_immediateUpdate_oneNRA A₀
  obtain ⟨B, hBB₀, hBdef⟩ := exists_immediateUpdate_oneNRA B₀
  obtain ⟨K, hK⟩ := exists_bounded_certificate hwqo A B hAdef hBdef
  exact ⟨Q₁ × Bool, Q₂ × Bool, inferInstance, inferInstance, A, B, K, hAA₀.trans hAL₀,
    hBB₀.trans hBL₀, hK⟩

end Cslib.Automata.Register
