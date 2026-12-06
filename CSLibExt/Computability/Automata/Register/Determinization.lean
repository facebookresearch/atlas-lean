/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.MyhillNerode
public import CSLibExt.Foundations.Nominal.PartitionBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Deterministic collapse for NRA ∩ co-NRA and URA universality

This module formalizes the primary theorem and Section 7 application of Klin, Lasota, and
Toruńczyk (FoSSaCS 2021):

* **Theorem 1** (`nra_and_coNra_imp_dra`, `draRecognizable_iff_nra_and_coNra`): over equality
  atoms, if a data language and its complement are both recognizable by nondeterministic register
  automata without guessing, then both are recognizable by deterministic register automata
  (`NRA ∩ co-NRA = DRA`).
* **Corollary 1** (`ura_reachable_card_le`): for any universal unambiguous register automaton over
  equality atoms whose reachable configurations are all nonempty, the number of configurations
  reachable along any input word is bounded by a computable constant `M`.
* **Truncated powerset automaton** (`truncatedPowersetDA`,
  `truncatedPowersetDA_universal_iff`): the orbit-finite deterministic automaton on sets of at most
  `M` configurations recognizes a sublanguage of `L(A)` that is universal iff `L(A)` is universal,
  yielding the reduction behind Theorem 4 (decidability of URA universality).

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Theorem 1, Section 6, Corollary 1, and
  Section 7.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Theorem 1: `NRA ∩ co-NRA = DRA` over equality atoms -/

section Theorem1

/-- Package a configuration language of an equality-atom NRA as a finitely supported subset of
`DataWord S Atom`. -/
private def configFSSet {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    FSSet Atom (DataWord S Atom) where
  carrier := DataWord.ofLang (A.configLang c)
  finiteSupport := ⟨c.atoms, A.configLang_supported c⟩

private theorem configFSSet_smul {Atom S Q : Type*} [DecidableEq Atom] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (π : Equiv.Perm Atom) (c : Config Q Atom r) :
    configFSSet A (π • c) = π • configFSSet A c := by
  ext w
  let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π
  have h1 : A.configLang (π' • c) = actLang π' (A.configLang c) := A.configLang_smul π' c
  change w ∈ DataWord.ofLang (A.configLang (π' • c)) ↔ w ∈ π • DataWord.ofLang (A.configLang c)
  rw [h1, DataWord.smul_ofLang]
  rfl

private theorem card_permSupp_configFSSet_le {Atom S Q : Type*} [Infinite Atom] [DecidableEq Atom]
    {r : ℕ} (A : RegisterAutomaton (eqStructure Atom) S Q r) (c : Config Q Atom r) :
    (permSupp (Atom := Atom) (configFSSet A c)).card ≤ r := by
  have hsup : MulAction.Supports (Equiv.Perm Atom) (c.atoms : Set Atom) (configFSSet A c) :=
    FSSet.supports_iff_carrier.mpr (A.configLang_supported c)
  exact (Finset.card_le_card (permSupp_subset hsup)).trans c.card_atoms_le

/-- An upper bound for the number of orbits of configurations of two input automata together. -/
def pairOrbitBound (q₁ r₁ q₂ r₂ : ℕ) : ℕ := q₁ * (r₁ + 1) ^ r₁ + q₂ * (r₂ + 1) ^ r₂

/-- Positive register budget for determinizing a complementary pair with at most `l`
configuration orbits and at most `d` registers on either side. -/
def detRegisterBound (l d : ℕ) : ℕ := max 1 (splitSupportBound (2 * d) l d)

/-- **Quantitative determinization.** For concrete no-guessing automata with complementary
languages, the split bounds give a positive register budget and a bound on finite control.
The register and control bounds are numerical; the existence proof need not compute a machine. -/
theorem exists_dra_of_complementary_nras {Atom S Q₁ Q₂ : Type*} [Infinite Atom] [Finite S]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ} {L : Language (S × Atom)}
    (A : RegisterAutomaton (eqStructure Atom) S Q₁ r₁)
    (B : RegisterAutomaton (eqStructure Atom) S Q₂ r₂) (hAL : A.language = L)
    (hBL : B.language = Lᶜ) :
    let l := pairOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
    let d := max r₁ r₂
    let r := detRegisterBound l d
    ∃ n ≤ splitOrbitBound l d * r ^ r, ∃ D : RegisterAutomaton (eqStructure Atom) S (Fin n) r,
      D.IsDeterministic ∧ D.language = L := by
  classical
  have hL_eqv : IsEquivariantLang (Equiv.Perm Atom) L := by
    rw [← hAL]
    intro π
    exact A.language_equivariant ((RelAut.eqAutEquivPerm Atom).symm π)
  -- Disjoint union of configurations of `A` and `B`, mapped to their finitely supported languages.
  let cfgToFS : Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂ → FSSet Atom (DataWord S Atom)
    | .inl c => configFSSet A c
    | .inr c => configFSSet B c
  have hcfgToFS_eqv : ∀ (π : Equiv.Perm Atom) (c : Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂),
      cfgToFS (π • c) = π • cfgToFS c := by
    intro π c
    cases c with
    | inl c => exact configFSSet_smul A π c
    | inr c => exact configFSSet_smul B π c
  let ℱ : Set (FSSet Atom (DataWord S Atom)) := Set.range cfgToFS
  have hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ ⟨c, rfl⟩
    exact ⟨π • c, hcfgToFS_eqv π c⟩
  let l : ℕ := Nat.card Q₁ * (r₁ + 1) ^ r₁ + Nat.card Q₂ * (r₂ + 1) ^ r₂
  let d : ℕ := max r₁ r₂
  have hCorb : HasAtMostOrbits (Equiv.Perm Atom)
      (Set.univ : Set (Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂)) l := by
    have hsum := (Config.hasAtMostOrbits_config Q₁ Atom r₁).sum
      (Config.hasAtMostOrbits_config Q₂ Atom r₂)
    have huniv : (Sum.inl '' (Set.univ : Set (Config Q₁ Atom r₁)) ∪
        Sum.inr '' (Set.univ : Set (Config Q₂ Atom r₂))) = Set.univ := by
      ext c; cases c <;> simp
    rwa [huniv] at hsum
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l := by
    simpa [ℱ, Set.image_univ] using hCorb.image hcfgToFS_eqv
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ d := by
    rintro _ ⟨c, rfl⟩
    cases c with
    | inl c => exact (card_permSupp_configFSSet_le A c).trans (le_max_left _ _)
    | inr c => exact (card_permSupp_configFSSet_le B c).trans (le_max_right _ _)
  -- Lemma 1: the set of splits of `ℱ` has at most `splitOrbitBound l d` orbits.
  have hSplitsOrb := hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  -- Every word `v` induces a split `(U_v, V_v)` of `ℱ`.
  have hwordSplit : ∀ v : List (S × Atom),
      IsSplit (FSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      exact hw₂ hw₁
    have hcov : DataWord.ofLang (L.leftQuotient v) ∪ DataWord.ofLang (Lᶜ.leftQuotient v) =
        Set.univ := by
      ext w
      simp only [Set.mem_union, DataWord.mem_ofLang, Language.mem_leftQuotient,
        Set.mem_univ, iff_true]
      exact em _
    have hAfin : (A.reachable v).Finite := A.reachable_finite v
    have hBfin : (B.reachable v).Finite := B.reachable_finite v
    refine ⟨hcov, hdisj, ?_, ?_⟩
    · refine ⟨hAfin.toFinset.image fun c => DataWord.ofLang (A.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configFSSet A c, ⟨Sum.inl c, rfl⟩, rfl⟩
      · ext w
        rw [← hAL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (A.leftQuotient_language v)
        change (w.toList ∈ A.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ A.reachable v, (A.configLang c : Set (List (S × Atom)))) at hq
        rw [hq]
        constructor
        · intro hw
          obtain ⟨K, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
          exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩
        · intro hw
          obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
          exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (A.configLang c),
            Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (B.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configFSSet B c, ⟨Sum.inr c, rfl⟩, rfl⟩
      · ext w
        rw [← hBL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (B.leftQuotient_language v)
        change (w.toList ∈ B.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ B.reachable v, (B.configLang c : Set (List (S × Atom)))) at hq
        rw [hq]
        constructor
        · intro hw
          obtain ⟨K, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
          exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩
        · intro hw
          obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
          exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (B.configLang c),
            Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩
  -- Embed `DataNerodeClass L hL_eqv` equivariantly and injectively into the splits of `ℱ`.
  let toSplit : DataNerodeClass L hL_eqv →
      Set (DataWord S Atom) × Set (DataWord S Atom) := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (by
        intro u v huv
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z
          exact not_congr ((nerodeRel_iff.mp huv) z)
        rw [h1, h2]) q.toNerode
  have htoSplit_eqv : ∀ (π : Equiv.Perm Atom) (q : DataNerodeClass L hL_eqv),
      toSplit (π • q) = π • toSplit q := by
    intro π q
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × Atom)), IsEquivariantLang (Equiv.Perm Atom) K →
          DataWord.ofLang (K.leftQuotient (actWord π v)) =
            π • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK
        ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK π⁻¹ (actWord π v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hL_eqv.compl)
  have htoSplit_maps : Set.MapsTo toSplit Set.univ
      {p : Set (DataWord S Atom) × Set (DataWord S Atom) |
        IsSplit (FSSet.carrier '' ℱ) p.1 p.2} := by
    intro q _
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v => exact hwordSplit v
  have htoSplit_inj : Set.InjOn toSplit Set.univ := by
    intro q₁ _ q₂ _ hEq
    rcases q₁ with ⟨q₁⟩
    rcases q₂ with ⟨q₂⟩
    induction q₁ using Quotient.inductionOn with
    | _ u =>
      induction q₂ using Quotient.inductionOn with
      | _ v =>
        have h1 : DataWord.ofLang (L.leftQuotient u) = DataWord.ofLang (L.leftQuotient v) :=
          congrArg Prod.fst hEq
        exact DataNerodeClass.ext (Quotient.sound (DataWord.ofLang_injective h1))
  have hNerodeOrb : HasAtMostOrbits (Equiv.Perm Atom)
      (Set.univ : Set (DataNerodeClass L hL_eqv)) (splitOrbitBound l d) :=
    hSplitsOrb.of_injOn htoSplit_eqv htoSplit_maps htoSplit_inj (fun _ _ _ => Set.mem_univ _)
  have hdim (q : DataNerodeClass L hL_eqv) :
      (permSupp (Atom := Atom) q).card ≤ detRegisterBound l d := by
    obtain ⟨T, hT, hU, hV⟩ :=
      splits_support_card_le hℱinv hℱorb hℱdim (htoSplit_maps (Set.mem_univ q))
    have hs : MulAction.Supports (Equiv.Perm Atom) (T : Set Atom) q := by
      intro π hπ
      apply htoSplit_inj (Set.mem_univ _) (Set.mem_univ _)
      rw [htoSplit_eqv]
      exact Prod.ext (hU π hπ) (hV π hπ)
    exact ((Finset.card_le_card (permSupp_subset hs)).trans hT).trans (le_max_right _ _)
  exact exists_dra_of_nerode_bounds hL_eqv (Nat.zero_lt_one.trans_le (Nat.le_max_left _ _))
    hNerodeOrb hdim

/-- **Theorem 1** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): over equality atoms, if a data
language `L` and its complement `Lᶜ` are both recognizable by nondeterministic register automata
(without guessing), then both `L` and `Lᶜ` are recognizable by deterministic register automata. -/
theorem nra_and_coNra_imp_dra {Atom S : Type*} [Infinite Atom] [Finite S]
    {L : Language (S × Atom)}
    (hL : IsNRARecognizable (eqStructure Atom) L)
    (hLc : IsNRARecognizable (eqStructure Atom) Lᶜ) :
    IsDRARecognizable (eqStructure Atom) L ∧ IsDRARecognizable (eqStructure Atom) Lᶜ := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  obtain ⟨n, _, D, hD, hDL⟩ := exists_dra_of_complementary_nras A B hAL hBL
  have hr : 0 < detRegisterBound (pairOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) (max r₁ r₂) :=
    Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  have h : IsDRARecognizable (eqStructure Atom) L := ⟨_, hr, Fin n, inferInstance, D, hD, hDL⟩
  exact ⟨h, h.compl⟩

/-- Equality of language classes over equality atoms (Klin, Lasota, and Toruńczyk, FoSSaCS 2021):
`DRA = NRA ∩ co-NRA`. -/
theorem draRecognizable_iff_nra_and_coNra {Atom S : Type*} [Infinite Atom] [Finite S]
    {L : Language (S × Atom)} :
    IsDRARecognizable (eqStructure Atom) L ↔
      IsNRARecognizable (eqStructure Atom) L ∧ IsNRARecognizable (eqStructure Atom) Lᶜ :=
  ⟨fun h => ⟨h.toNRA, h.compl.toNRA⟩, fun ⟨hL, hLc⟩ => (nra_and_coNra_imp_dra hL hLc).1⟩

end Theorem1

/-! ### Section 7: Corollary 1 and the truncated powerset automaton for URA -/

section URA

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- Convert a multi-step `Run` into an explicit configuration sequence starting at `c₁` and ending
at `c₂`. -/
private theorem exists_trace_of_run {A : RegisterAutomaton M S Q r}
    {c₁ c₂ : Config Q Atom r} {w : List (S × Atom)} (h : A.Run c₁ w c₂) :
    ∃ cs : List (Config Q Atom r), ∃ hlen : cs.length = w.length + 1,
      cs[0]'(by omega) = c₁ ∧
      cs[w.length]'(by omega) = c₂ ∧
      ∀ (i : ℕ) (hi : i < w.length),
        A.Step (cs[i]'(by omega)) (w[i]'hi) (cs[i + 1]'(by omega)) := by
  induction h with
  | nil c =>
    refine ⟨[c], rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @cons c c₁ c₂ p w hs _ ih =>
    obtain ⟨cs, hlen, h0, hlast, hsteps⟩ := ih
    refine ⟨c :: cs, by simp [hlen], rfl, ?_, ?_⟩
    · simpa using hlast
    · intro i hi
      cases i with
      | zero =>
        simpa [h0] using hs
      | succ i =>
        have hi' : i < w.length := Nat.lt_of_succ_lt_succ hi
        simpa using hsteps i hi'

/-- Concatenate two run traces sharing their middle configuration. -/
private theorem isAcceptingRunTrace_of_split {A : RegisterAutomaton M S Q r}
    {q₀ : Q} (hq₀ : q₀ ∈ A.init) {w u : List (S × Atom)} {c c' : Config Q Atom r}
    (h₁ : A.Run (Config.init q₀) w c) (h₂ : A.Run c u c') (hacc : c'.state ∈ A.accept) :
    ∃ cs : List (Config Q Atom r), ∃ hlen : cs.length = (w ++ u).length + 1,
      A.IsAcceptingRunTrace (w ++ u) cs ∧ cs[w.length]'(by simp [hlen]) = c := by
  have hwu : (w ++ u).length = w.length + u.length := List.length_append
  obtain ⟨cs₁, hlen₁, h0₁, hlast₁, hsteps₁⟩ := exists_trace_of_run h₁
  obtain ⟨cs₂, hlen₂, h0₂, hlast₂, hsteps₂⟩ := exists_trace_of_run h₂
  let cs := cs₁ ++ cs₂.tail
  have htail_len : cs₂.tail.length = u.length := by
    cases cs₂ with
    | nil => simp at hlen₂
    | cons _ _ => simp at hlen₂ ⊢; omega
  have hlen : cs.length = (w ++ u).length + 1 := by
    simp [cs, hlen₁, htail_len, hwu]
    omega
  have hget_left : ∀ (i : ℕ) (hi : i < cs₁.length),
      cs[i]'(by simp [cs]; omega) = cs₁[i]'hi := fun i hi =>
    List.getElem_append_left hi
  have hget_right : ∀ (j : ℕ) (hj : j < u.length),
      cs[w.length + 1 + j]'(by omega) = cs₂[j + 1]'(by omega) := by
    intro j hj
    have hidx : cs₁.length ≤ w.length + 1 + j := by omega
    rw [List.getElem_append_right hidx]
    have hsub : w.length + 1 + j - cs₁.length = j := by omega
    cases cs₂ with
    | nil => simp at hlen₂
    | cons _ _ => simp [hsub]
  refine ⟨cs, hlen, ⟨⟨hlen, ⟨q₀, hq₀, ?_⟩, ?_⟩, ⟨by omega, ?_⟩⟩, ?_⟩
  · rw [hget_left 0 (by omega)]
    exact h0₁
  · intro i hi
    by_cases hlt : i < w.length
    · have hw : (w ++ u)[i]'hi = w[i]'hlt := List.getElem_append_left hlt
      rw [hw, hget_left i (by omega), hget_left (i + 1) (by omega)]
      exact hsteps₁ i hlt
    · have hge : w.length ≤ i := Nat.le_of_not_lt hlt
      have hj : i - w.length < u.length := by omega
      have hw : (w ++ u)[i]'hi = u[i - w.length]'hj := List.getElem_append_right hge
      rw [hw]
      by_cases hj0 : i - w.length = 0
      · have hiw : i = w.length := by omega
        have hcs_i : cs[i]'(by omega) = cs₂[0]'(by omega) := by
          rw [hget_left i (by omega)]
          have : cs₁[i]'(by omega) = cs₁[w.length]'(by omega) := by congr 1
          rw [this, hlast₁, h0₂]
        have hcs_next : cs[i + 1]'(by omega) = cs₂[1]'(by omega) := by
          have : i + 1 = w.length + 1 + 0 := by omega
          simpa [this] using hget_right 0 (by omega)
        have hu_eq : u[i - w.length]'hj = u[0]'(by omega) := by congr 1
        rw [hcs_i, hcs_next, hu_eq]
        exact hsteps₂ 0 (by omega)
      · let j' := i - w.length - 1
        have hj' : j' + 1 = i - w.length := by omega
        have hcs_i : cs[i]'(by omega) = cs₂[j' + 1]'(by omega) := by
          have : i = w.length + 1 + j' := by omega
          simpa [this] using hget_right j' (by omega)
        have hcs_next : cs[i + 1]'(by omega) = cs₂[j' + 2]'(by omega) := by
          have : i + 1 = w.length + 1 + (j' + 1) := by omega
          simpa [this] using hget_right (j' + 1) (by omega)
        have hu_eq : u[i - w.length]'hj = u[j' + 1]'(by omega) := by congr 1; exact hj'.symm
        rw [hcs_i, hcs_next, hu_eq]
        exact hsteps₂ (j' + 1) (by omega)
  · cases hu : u.length with
    | zero =>
      have hidx : cs.length - 1 = w.length := by omega
      have hlast : cs[cs.length - 1]'(by omega) = c := by
        rw [hget_left (cs.length - 1) (by omega)]
        simpa [hidx] using hlast₁
      have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu
      subst hu_nil
      cases h₂
      rwa [hlast]
    | succ m =>
      have hidx : cs.length - 1 = w.length + 1 + m := by omega
      have hlast : cs[cs.length - 1]'(by omega) = c' := by
        have := hget_right m (by omega)
        have h1 : cs[cs.length - 1]'(by omega) = cs[w.length + 1 + m]'(by omega) := by congr 1
        rw [h1, this]
        simpa [hu] using hlast₂
      rwa [hlast]
  · rw [hget_left w.length (by omega)]
    exact hlast₁

/-- In an unambiguous register automaton, configurations reachable along the same prefix `w` have
pairwise disjoint configuration languages. -/
theorem configLang_disjoint_of_isUnambiguous {A : RegisterAutomaton M S Q r}
    (hURA : A.IsUnambiguous) {w : List (S × Atom)} {c₁ c₂ : Config Q Atom r}
    (hc₁ : c₁ ∈ A.reachable w) (hc₂ : c₂ ∈ A.reachable w) (hne : c₁ ≠ c₂) :
    Disjoint (A.configLang c₁ : Set (List (S × Atom))) (A.configLang c₂) := by
  refine Set.disjoint_left.mpr fun u hu₁ hu₂ => ?_
  obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
  obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
  obtain ⟨c₁', hs₁, hacc₁⟩ := hu₁
  obtain ⟨c₂', hs₂, hacc₂⟩ := hu₂
  obtain ⟨cs₁, hlen₁, htr₁, hmid₁⟩ := isAcceptingRunTrace_of_split hq₁ hr₁ hs₁ hacc₁
  obtain ⟨cs₂, hlen₂, htr₂, hmid₂⟩ := isAcceptingRunTrace_of_split hq₂ hr₂ hs₂ hacc₂
  have hcsEq : cs₁ = cs₂ := hURA (w ++ u) cs₁ cs₂ htr₁ htr₂
  apply hne
  rw [← hmid₁, ← hmid₂]
  subst hcsEq
  rfl

/-- **Corollary 1** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021): let `A` be a universal
unambiguous register automaton over equality atoms whose reachable configurations are all nonempty.
Then along every input word `w`, `A` reaches at most
`partitionSizeBound (Nat.card Q * (r + 1) ^ r) r` distinct configurations. -/
theorem ura_reachable_card_le {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (hURA : A.IsUnambiguous)
    (hNonempty : ∀ w, ∀ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom))).Nonempty)
    (hUniv : A.language = Set.univ) (w : List (S × Atom)) :
    Nat.card (A.reachable w) ≤ partitionSizeBound (Nat.card Q * (r + 1) ^ r) r := by
  classical
  let l : ℕ := Nat.card Q * (r + 1) ^ r
  let ℱ : Set (FSSet Atom (DataWord S Atom)) := Set.range (configFSSet A)
  have hℱinv : ∀ π : Equiv.Perm Atom, ∀ {F}, F ∈ ℱ → π • F ∈ ℱ := by
    rintro π _ ⟨c, rfl⟩
    exact ⟨π • c, configFSSet_smul A π c⟩
  have hℱorb : HasAtMostOrbits (Equiv.Perm Atom) ℱ l := by
    simpa [ℱ, Set.image_univ] using
      (Config.hasAtMostOrbits_config Q Atom r).image (configFSSet_smul A)
  have hℱdim : ∀ F ∈ ℱ, (permSupp (Atom := Atom) F).card ≤ r := by
    rintro _ ⟨c, rfl⟩
    exact card_permSupp_configFSSet_le A c
  have hfin : (A.reachable w).Finite := A.reachable_finite w
  let Rfin : Finset (Config Q Atom r) := hfin.toFinset
  let P : Finset (FSSet Atom (DataWord S Atom)) := Rfin.image (configFSSet A)
  have hinjOn : Set.InjOn (configFSSet A) (Rfin : Set (Config Q Atom r)) := by
    intro c₁ hc₁ c₂ hc₂ hEq
    by_contra hne
    have hc₁' : c₁ ∈ A.reachable w := hfin.mem_toFinset.mp hc₁
    have hc₂' : c₂ ∈ A.reachable w := hfin.mem_toFinset.mp hc₂
    obtain ⟨u, hu⟩ := hNonempty w c₁ hc₁'
    have hdisj := configLang_disjoint_of_isUnambiguous hURA hc₁' hc₂' hne
    have hu₂ : u ∈ (A.configLang c₂ : Set (List (S × Atom))) := by
      have hcarrier : (configFSSet A c₁).carrier = (configFSSet A c₂).carrier :=
        congrArg FSSet.carrier hEq
      have := congrArg (fun K => (⟨u⟩ : DataWord S Atom) ∈ K) hcarrier
      exact this.mp hu
    exact Set.disjoint_left.mp hdisj hu hu₂
  have hPcard : P.card = Rfin.card := Finset.card_image_of_injOn hinjOn
  have hPsub : (↑P : Set (FSSet Atom (DataWord S Atom))) ⊆ ℱ := by
    intro F hF
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact ⟨c, rfl⟩
  have hPne : ∀ F ∈ P, F.carrier.Nonempty := by
    intro F hF
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨u, hu⟩ := hNonempty w c (hfin.mem_toFinset.mp hc)
    exact ⟨⟨u⟩, hu⟩
  have hPdisj : (P : Set (FSSet Atom (DataWord S Atom))).PairwiseDisjoint FSSet.carrier := by
    intro F₁ hF₁ F₂ hF₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hF₂
    have hcne : c₁ ≠ c₂ := fun h => hne (congrArg (configFSSet A) h)
    have hdisj := configLang_disjoint_of_isUnambiguous hURA
      (hfin.mem_toFinset.mp hc₁) (hfin.mem_toFinset.mp hc₂) hcne
    change Disjoint (configFSSet A c₁).carrier (configFSSet A c₂).carrier
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj hx₁ hx₂
  have hPcov : (⋃ F ∈ P, F.carrier) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hmem : x.toList ∈ A.language.leftQuotient w := by
      rw [Language.mem_leftQuotient, hUniv]
      exact Set.mem_univ _
    have hq := congrArg (x.toList ∈ ·) (A.leftQuotient_language w)
    change (x.toList ∈ A.language.leftQuotient w) =
      (x.toList ∈ ⋃ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom)))) at hq
    rw [hq] at hmem
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.mem_iUnion₂.mpr ⟨configFSSet A c,
      Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hc), hxc⟩
  have hbound : P.card ≤ partitionSizeBound l r :=
    card_le_of_isFinitePartition hℱinv hℱorb hℱdim hPsub hPne hPdisj hPcov
  have hnatCard : Nat.card (A.reachable w) = Rfin.card := by
    rw [Nat.card_coe_set_eq, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  change Nat.card (A.reachable w) ≤ partitionSizeBound l r
  omega

/-- State space of the truncated powerset automaton (`Option` of sets of at most `M` configurations,
where `none` represents overflow beyond `M` reachable configurations). -/
abbrev TruncState (Q Atom : Type*) (r M : ℕ) : Type _ :=
  Option {X : Finset (Config Q Atom r) // X.card ≤ M}

/-- Action of `Equiv.Perm Atom` on subsets of at most `M` configurations. -/
@[instance_reducible]
noncomputable def instMulActionTruncState (Q Atom : Type*) (r M : ℕ) :
    MulAction (Equiv.Perm Atom) (TruncState Q Atom r M) := by
  classical
  exact
    { smul := fun π s => s.map fun X =>
        ⟨X.1.image (π • ·), Finset.card_image_le.trans X.2⟩
      one_smul := fun s => by
        cases s with
        | none => rfl
        | some X =>
          apply congrArg some
          apply Subtype.ext
          ext c
          simp
      mul_smul := fun π σ s => by
        cases s with
        | none => rfl
        | some X =>
          apply congrArg some
          apply Subtype.ext
          ext c
          simp [Finset.mem_image, mul_smul] }

private theorem flatIdx_lt {M r : ℕ} (i : Fin M) (j : Fin r) : i.1 * r + j.1 < M * r :=
  calc i.1 * r + j.1 < i.1 * r + r := Nat.add_lt_add_left j.2 _
    _ = (i.1 + 1) * r := (Nat.succ_mul i.1 r).symm
    _ ≤ M * r := Nat.mul_le_mul_right r i.2

/-- The truncated powerset state space `TruncState Q Atom r M` has at most
`1 + (|Q| + 1) ^ M * (M * r + 1) ^ (M * r)` orbits over equality atoms: the overflow state, and an
orbit for each choice of `M` optional control states and of an equality type of `M * r` optional
register values. -/
theorem hasAtMostOrbits_truncState (Q Atom : Type*) [Finite Q] [Infinite Atom] (r M : ℕ) :
    letI := instMulActionTruncState Q Atom r M
    HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (TruncState Q Atom r M))
      (1 + (Nat.card Q + 1) ^ M * (M * r + 1) ^ (M * r)) := by
  classical
  let _ := instMulActionTruncState Q Atom r M
  let _ := Fintype.ofFinite Q
  let Tup := Option ((Fin M → Option Q) × (Fin (M * r) → Option Atom))
  let toTrunc : Tup → TruncState Q Atom r M
    | none => none
    | some (qs, regs) =>
      let item : Fin M → Finset (Config Q Atom r) := fun i =>
        match qs i with
        | none => ∅
        | some q => {⟨q, fun j : Fin r => regs ⟨i.1 * r + j.1, flatIdx_lt i j⟩⟩}
      let img : Finset (Config Q Atom r) := Finset.univ.biUnion item
      have hcard : img.card ≤ M := by
        calc img.card ≤ ∑ i : Fin M, (item i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum fun i _ => by
              dsimp only [item]; cases qs i <;> simp
          _ = M := by simp
      some ⟨img, hcard⟩
  let _ : MulAction (Equiv.Perm Atom) Tup :=
    { smul := fun π t => t.map fun p => (p.1, π • p.2)
      one_smul := fun t => by
        cases t with
        | none => rfl
        | some p => exact congrArg some (Prod.ext rfl (one_smul _ _))
      mul_smul := fun π σ t => by
        cases t with
        | none => rfl
        | some p => exact congrArg some (Prod.ext rfl (mul_smul _ _ _)) }
  have htoTrunc_eqv : ∀ (π : Equiv.Perm Atom) (t : Tup), toTrunc (π • t) = π • toTrunc t := by
    intro π t
    cases t with
    | none => rfl
    | some p =>
      rcases p with ⟨qs, regs⟩
      apply congrArg some
      apply Subtype.ext
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hi⟩
        cases hq : qs i with
        | none => simp [hq] at hi
        | some q =>
          simp only [hq, Finset.mem_singleton] at hi
          refine ⟨⟨q, fun j : Fin r => regs ⟨i.1 * r + j.1, flatIdx_lt i j⟩⟩,
            ⟨i, by simp [hq]⟩, ?_⟩
          rw [hi]
          exact Config.ext rfl (funext fun j => rfl)
      · rintro ⟨c₀, ⟨i, hi⟩, rfl⟩
        cases hq : qs i with
        | none => simp [hq] at hi
        | some q =>
          simp only [hq, Finset.mem_singleton] at hi
          refine ⟨i, ?_⟩
          simp only [hq, Finset.mem_singleton]
          rw [hi]
          exact Config.ext rfl (funext fun j => rfl)
  have htoTrunc_surj : Function.Surjective toTrunc := by
    intro s
    cases s with
    | none => exact ⟨none, rfl⟩
    | some X =>
      obtain ⟨L, hLnodup, hLmem⟩ : ∃ L : List (Config Q Atom r), L.Nodup ∧ ∀ c, c ∈ L ↔ c ∈ X.1 :=
        ⟨X.1.toList, X.1.nodup_toList, fun c => Finset.mem_toList⟩
      have hLlen : L.length ≤ M := by
        have : L.length = X.1.card := by
          rw [← List.toFinset_card_of_nodup hLnodup]
          congr 1
          ext c
          simp [hLmem]
        omega
      let qs : Fin M → Option Q := fun i =>
        if hi : i.1 < L.length then some (L[i.1]'hi).state else none
      let regs : Fin (M * r) → Option Atom := fun idx =>
        if hr0 : r = 0 then none
        else
          let i := idx.1 / r
          let j := idx.1 % r
          if hi : i < L.length then (L[i]'hi).regs ⟨j, Nat.mod_lt _ (Nat.pos_of_ne_zero hr0)⟩
          else none
      refine ⟨some (qs, regs), ?_⟩
      apply congrArg some
      apply Subtype.ext
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [qs] at hi
        split_ifs at hi with hlt
        · simp only [Finset.mem_singleton] at hi
          have hEq : c = L[i.1]'hlt := by
            rw [hi]
            refine Config.ext rfl (funext fun j => ?_)
            have hr0 : r ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
            have hdiv : (i.1 * r + j.1) / r = i.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hr0),
                Nat.div_eq_of_lt j.2, add_zero]
            have hmod : (i.1 * r + j.1) % r = j.1 := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
            simp only [regs, hr0, ↓reduceDIte, hdiv, hlt, hmod]
          rw [hEq]
          exact (hLmem _).mp (List.getElem_mem hlt)
        · exact False.elim (Finset.notMem_empty _ hi)
      · intro hcX
        have hcL : c ∈ L := (hLmem c).mpr hcX
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcL
        refine ⟨⟨i, lt_of_lt_of_le hi hLlen⟩, ?_⟩
        simp only [qs, hi, ↓reduceDIte, Finset.mem_singleton]
        refine Config.ext rfl (funext fun j => ?_)
        have hr0 : r ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
        have hdiv : (i * r + j.1) / r = i := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hr0),
            Nat.div_eq_of_lt j.2, add_zero]
        have hmod : (i * r + j.1) % r = j.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        simp only [regs, hr0, ↓reduceDIte, hdiv, hi, hmod]
  -- Bound the orbits of `Tup` using `hasAtMostOrbits_fin_option Atom (M * r)`.
  obtain ⟨rRegs, hrRegs_card, -, hrRegs_cov⟩ := hasAtMostOrbits_fin_option Atom (M * r)
  let tupReps : Finset Tup :=
    insert none ((Finset.univ : Finset (Fin M → Option Q)).biUnion fun qs =>
      rRegs.image fun rg => some (qs, rg))
  have hTupOrb : HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set Tup) tupReps.card := by
    refine ⟨tupReps, le_rfl, Set.subset_univ _, ?_⟩
    intro t _
    cases t with
    | none => exact ⟨none, Finset.mem_insert_self _ _, 1, rfl⟩
    | some p =>
      rcases p with ⟨qs, rg⟩
      obtain ⟨rg₀, hrg₀, π, hπ⟩ := hrRegs_cov rg (Set.mem_univ _)
      refine ⟨some (qs, rg₀), Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨qs, Finset.mem_univ _, Finset.mem_image_of_mem _ hrg₀⟩), π, ?_⟩
      change some (qs, π • rg₀) = some (qs, rg)
      exact congrArg (fun v => some (qs, v)) hπ
  have hcard : tupReps.card ≤ 1 + (Nat.card Q + 1) ^ M * (M * r + 1) ^ (M * r) := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [add_comm _ 1]
    refine Nat.add_le_add_left ?_ 1
    calc _ ≤ ∑ _qs : Fin M → Option Q, rRegs.card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ = (Nat.card Q + 1) ^ M * rRegs.card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
            Fintype.card_option, Fintype.card_fin, Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_left _ hrRegs_card
  have hImg := hTupOrb.image htoTrunc_eqv
  rw [Set.image_univ, htoTrunc_surj.range_eq] at hImg
  exact hImg.mono hcard

/-- The truncated powerset state space `TruncState Q Atom r M` is orbit-finite over equality
atoms. -/
theorem orbitFinite_truncState (Q Atom : Type*) [Finite Q] [Infinite Atom] (r M : ℕ) :
    letI := instMulActionTruncState Q Atom r M
    OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set (TruncState Q Atom r M)) :=
  letI := instMulActionTruncState Q Atom r M
  (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
    ⟨_, hasAtMostOrbits_truncState Q Atom r M⟩

/-- **Truncated powerset automaton** `A'` (Section 7 of Klin, Lasota, and Toruńczyk, FoSSaCS 2021):
an orbit-finite deterministic automaton tracking subsets of at most `M` reachable configurations of
`A`, moving to overflow (`none`) whenever the set size exceeds `M`. -/
noncomputable def truncatedPowersetDA {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (M : ℕ) :
    letI := instMulActionTruncState Q Atom r M
    OrbitFiniteDA (Equiv.Perm Atom) Atom S (TruncState Q Atom r M) := by
  classical
  letI := instMulActionTruncState Q Atom r M
  let _ := Fintype.ofFinite Q
  let initSet : Finset (Config Q Atom r) :=
    (Finset.univ.filter fun q : Q => q ∈ A.init).image Config.init
  let nextSet (X : Finset (Config Q Atom r)) (p : S × Atom) : Finset (Config Q Atom r) :=
    (X.biUnion fun c =>
      A.rules_finite.toFinset.filter (fun t =>
        t.src = c.state ∧ t.label = p.1 ∧
          QFFormula.evalPartial (eqStructure Atom) c.regs p.2 t.guard)
      |>.image fun t => ⟨t.dst, Config.update c.regs t.store p.2⟩)
  have hmem_nextSet : ∀ X p c', c' ∈ nextSet X p ↔ ∃ c ∈ X, A.Step c p c' := by
    intro X p c'
    simp only [nextSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Set.Finite.mem_toFinset, RegisterAutomaton.Step]
    constructor
    · rintro ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, rfl⟩
      exact ⟨c, hcX, t, ht, hsrc, hlab, rfl, hguard, rfl⟩
    · rintro ⟨c, hcX, t, ht, hsrc, hlab, hdst, hguard, hregs⟩
      exact ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, Config.ext hdst hregs.symm⟩
  have hnextSet_smul : ∀ (π : Equiv.Perm Atom) X p,
      nextSet (X.image (π • ·)) (actLetter π p) = (nextSet X p).image (π • ·) := by
    intro π X p
    let π' : RelAut (eqStructure Atom) := (RelAut.eqAutEquivPerm Atom).symm π
    ext c'
    rw [hmem_nextSet, Finset.mem_image]
    constructor
    · rintro ⟨c', hc', hstep⟩
      obtain ⟨c, hcX, rfl⟩ := Finset.mem_image.mp hc'
      refine ⟨π⁻¹ • c', (hmem_nextSet X p (π⁻¹ • c')).mpr ⟨c, hcX, ?_⟩, smul_inv_smul π c'⟩
      have h1 : π' • (π⁻¹ • c') = c' := smul_inv_smul π c'
      have h2 : A.Step (π' • c) (actLetter π' p) (π' • (π⁻¹ • c')) := by
        rw [h1]
        exact hstep
      exact (A.step_aut π' (c := c) (c' := π⁻¹ • c') (p := p)).mp h2
    · rintro ⟨c₀, hc₀, rfl⟩
      obtain ⟨c, hcX, hstep⟩ := (hmem_nextSet X p c₀).mp hc₀
      refine ⟨π • c, Finset.mem_image_of_mem _ hcX, ?_⟩
      exact (A.step_aut π' (c := c) (c' := c₀) (p := p)).mpr hstep
  exact
    { start := if h : initSet.card ≤ M then some ⟨initSet, h⟩ else none
      step := fun s p =>
        match s with
        | none => none
        | some X =>
          let Y := nextSet X.1 p
          if h : Y.card ≤ M then some ⟨Y, h⟩ else none
      accept := {s | match s with | none => False | some X => ∃ c ∈ X.1, c.state ∈ A.accept}
      orbitFinite := orbitFinite_truncState Q Atom r M
      start_equivariant := fun π => by
        by_cases h : initSet.card ≤ M
        · simp only [h, ↓reduceDIte]
          apply congrArg some
          apply Subtype.ext
          ext c
          simp only [initSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            exact ⟨q, hq, (Config.smul_init π q).symm⟩
          · rintro ⟨q, hq, rfl⟩
            exact ⟨Config.init q, ⟨q, hq, rfl⟩, Config.smul_init π q⟩
        · simp [h]; rfl
      step_equivariant := fun π s p => by
        cases s with
        | none => rfl
        | some X =>
          have hcard : (nextSet (X.1.image (π • ·)) (actLetter π p)).card =
              (nextSet X.1 p).card := by
            rw [hnextSet_smul, Finset.card_image_of_injective _ (MulAction.injective π)]
          change (let Y := nextSet (X.1.image (π • ·)) (actLetter π p)
            if h : Y.card ≤ M then some (⟨Y, h⟩ : {Z : Finset (Config Q Atom r) // Z.card ≤ M})
            else none) =
            (if h : (nextSet X.1 p).card ≤ M then
              some (⟨nextSet X.1 p, h⟩ : {Z : Finset (Config Q Atom r) // Z.card ≤ M})
            else none).map fun Z =>
              (⟨Z.1.image (π • ·), Finset.card_image_le.trans Z.2⟩ :
                {Z : Finset (Config Q Atom r) // Z.card ≤ M})
          by_cases h : (nextSet X.1 p).card ≤ M
          · have h' : (nextSet (X.1.image (π • ·)) (actLetter π p)).card ≤ M := hcard ▸ h
            simp only [h, h', ↓reduceDIte, Option.map_some]
            apply congrArg some
            apply Subtype.ext
            exact hnextSet_smul π X.1 p
          · have h' : ¬(nextSet (X.1.image (π • ·)) (actLetter π p)).card ≤ M := hcard ▸ h
            simp only [h, h', ↓reduceDIte, Option.map_none]
      accept_equivariant := fun π => by
        ext s
        rw [Set.mem_smul_set_iff_inv_smul_mem]
        cases s with
        | none => rfl
        | some X =>
          change (∃ c ∈ X.1.image (π⁻¹ • ·), c.state ∈ A.accept) ↔ ∃ c ∈ X.1, c.state ∈ A.accept
          simp only [Finset.mem_image]
          exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hacc⟩ => ⟨c, hc, hacc⟩,
            fun ⟨c, hc, hacc⟩ => ⟨π⁻¹ • c, ⟨c, hc, rfl⟩, hacc⟩⟩ }

/-- **Section 7 (Theorem 4 reduction):** for any equality-atom NRA `A` and bound `M`, the truncated
powerset automaton `truncatedPowersetDA A M` accepts a sublanguage of `L(A)`. -/
theorem truncatedPowersetDA_accepts_subset {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r) (M : ℕ) :
    (truncatedPowersetDA A M).accepts ≤ A.language := by
  classical
  let D := truncatedPowersetDA A M
  have hinv : ∀ w : List (S × Atom),
      match D.eval w with
      | none => True
      | some X => (X.1 : Set (Config Q Atom r)) = A.reachable w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      change match D.start with
        | none => True
        | some X => (X.1 : Set (Config Q Atom r)) = A.reachable []
      dsimp only [D, truncatedPowersetDA]
      split_ifs with h
      · ext c
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          RegisterAutomaton.reachable, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q₀, hq₀, rfl⟩
          exact ⟨q₀, hq₀, .nil _⟩
        · rintro ⟨q₀, hq₀, hr⟩
          cases hr
          exact ⟨q₀, hq₀, rfl⟩
      · trivial
    | append_singleton w p ih =>
      simp only [DFA.eval, DFA.evalFrom_append_singleton]
      change match D.step (D.eval w) p with
        | none => True
        | some Y => (Y.1 : Set (Config Q Atom r)) = A.reachable (w ++ [p])
      cases hDw : D.eval w with
      | none => trivial
      | some X =>
        rw [hDw] at ih
        dsimp only [D, truncatedPowersetDA]
        split_ifs with hcard
        · ext c'
          simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Set.Finite.mem_toFinset, RegisterAutomaton.reachable, Set.mem_ofPred_eq,
            RegisterAutomaton.run_append_iff]
          constructor
          · rintro ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, rfl⟩
            have hcA : c ∈ A.reachable w := ih ▸ (Finset.mem_coe.mpr hcX)
            obtain ⟨q₀, hq₀, hr⟩ := hcA
            exact ⟨q₀, hq₀, c, hr, .cons ⟨t, ht, hsrc, hlab, rfl, hguard, rfl⟩ (.nil _)⟩
          · rintro ⟨q₀, hq₀, c, hr, hlast⟩
            cases hlast with
            | cons hs hnil =>
              cases hnil
              obtain ⟨t, ht, hsrc, hlab, hdst, hguard, hregs⟩ := hs
              have hcX : c ∈ X.1 := Finset.mem_coe.mp (ih.symm ▸ ⟨q₀, hq₀, hr⟩)
              exact ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, Config.ext hdst hregs.symm⟩
        · trivial
  intro w hw
  have hw' : D.eval w ∈ D.accept := hw
  have hi := hinv w
  cases hDw : D.eval w with
  | none =>
    rw [hDw] at hw'
    exact False.elim hw'
  | some X =>
    rw [hDw] at hw' hi
    obtain ⟨c, hcX, hacc⟩ := hw'
    exact ⟨c, hi ▸ (Finset.mem_coe.mpr hcX), hacc⟩

/-- Universality equivalence between a URA with nonempty configurations and its truncated powerset
automaton (Section 7 of Klin, Lasota, and Toruńczyk, FoSSaCS 2021). -/
theorem truncatedPowersetDA_universal_iff {Atom S Q : Type*} [Infinite Atom] [Finite Q] {r : ℕ}
    (A : RegisterAutomaton (eqStructure Atom) S Q r)
    (hURA : A.IsUnambiguous)
    (hNonempty : ∀ w, ∀ c ∈ A.reachable w, (A.configLang c : Set (List (S × Atom))).Nonempty) :
    let M := partitionSizeBound (Nat.card Q * (r + 1) ^ r) r
    A.language = Set.univ ↔ (truncatedPowersetDA A M).accepts = Set.univ := by
  classical
  let _ := Fintype.ofFinite Q
  intro M
  constructor
  · intro hUniv
    let D := truncatedPowersetDA A M
    have hbound : ∀ w, (A.reachable_finite w).toFinset.card ≤ M := by
      intro w
      have hb := ura_reachable_card_le A hURA hNonempty hUniv w
      have hcard : Nat.card (A.reachable w) = (A.reachable_finite w).toFinset.card := by
        let R := (A.reachable_finite w).toFinset
        change Nat.card (A.reachable w) = R.card
        rw [Nat.card_coe_set_eq, ← (A.reachable_finite w).coe_toFinset, Set.ncard_coe_finset]
      omega
    have hnoOverflow : ∀ w : List (S × Atom),
        ∃ X : {X : Finset (Config Q Atom r) // X.card ≤ M},
          D.eval w = some X ∧ (X.1 : Set (Config Q Atom r)) = A.reachable w := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        let initS : Finset (Config Q Atom r) :=
          (Finset.univ.filter fun q : Q => q ∈ A.init).image Config.init
        have hEq : (initS : Set (Config Q Atom r)) = A.reachable [] := by
          ext c
          simp only [initS, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, RegisterAutomaton.reachable, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨q₀, hq₀, rfl⟩
            exact ⟨q₀, hq₀, .nil _⟩
          · rintro ⟨q₀, hq₀, hr⟩
            cases hr
            exact ⟨q₀, hq₀, rfl⟩
        have hle : initS.card ≤ M := by
          have hsetEq : initS = (A.reachable_finite []).toFinset := by
            ext c
            rw [Set.Finite.mem_toFinset, ← hEq]
            rfl
          rw [hsetEq]
          exact hbound []
        refine ⟨⟨initS, hle⟩, ?_, hEq⟩
        dsimp only [D, truncatedPowersetDA, DFA.eval, DFA.evalFrom]
        simp only [initS, hle, ↓reduceDIte, List.foldl_nil]
      | append_singleton w p ih =>
        obtain ⟨X, hXw, hXeq⟩ := ih
        have hnextEq : ∀ Y : Finset (Config Q Atom r),
            (∀ c', c' ∈ Y ↔ ∃ c ∈ X.1, A.Step c p c') →
            (Y : Set (Config Q Atom r)) = A.reachable (w ++ [p]) := by
          intro Y hY
          ext c'
          rw [Finset.mem_coe, hY]
          simp only [RegisterAutomaton.reachable, Set.mem_ofPred_eq,
            RegisterAutomaton.run_append_iff]
          constructor
          · rintro ⟨c, hcX, hstep⟩
            have hcA : c ∈ A.reachable w := hXeq ▸ (Finset.mem_coe.mpr hcX)
            obtain ⟨q₀, hq₀, hr⟩ := hcA
            exact ⟨q₀, hq₀, c, hr, .cons hstep (.nil _)⟩
          · rintro ⟨q₀, hq₀, c, hr, hlast⟩
            cases hlast with
            | cons hs hnil =>
              cases hnil
              exact ⟨c, Finset.mem_coe.mp (hXeq.symm ▸ ⟨q₀, hq₀, hr⟩), hs⟩
        let Y : Finset (Config Q Atom r) :=
          X.1.biUnion fun c =>
            (A.rules_finite.toFinset.filter fun t =>
              t.src = c.state ∧ t.label = p.1 ∧
                QFFormula.evalPartial (eqStructure Atom) c.regs p.2 t.guard).image
              fun t => ⟨t.dst, Config.update c.regs t.store p.2⟩
        have hYeq : (Y : Set (Config Q Atom r)) = A.reachable (w ++ [p]) := by
          apply hnextEq
          intro c'
          simp only [Y, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Set.Finite.mem_toFinset, RegisterAutomaton.Step]
          constructor
          · rintro ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, rfl⟩
            exact ⟨c, hcX, t, ht, hsrc, hlab, rfl, hguard, rfl⟩
          · rintro ⟨c, hcX, t, ht, hsrc, hlab, hdst, hguard, hregs⟩
            exact ⟨c, hcX, t, ⟨ht, hsrc, hlab, hguard⟩, Config.ext hdst hregs.symm⟩
        have hYle : Y.card ≤ M := by
          have hsetEq : Y = (A.reachable_finite (w ++ [p])).toFinset := by
            ext c
            rw [Set.Finite.mem_toFinset, ← hYeq]
            rfl
          rw [hsetEq]
          exact hbound (w ++ [p])
        refine ⟨⟨Y, hYle⟩, ?_, hYeq⟩
        simp only [DFA.eval, DFA.evalFrom_append_singleton]
        change D.step (D.eval w) p = some ⟨Y, hYle⟩
        rw [hXw]
        dsimp only [D, truncatedPowersetDA]
        simp only [Y, hYle, ↓reduceDIte]
    ext w
    constructor
    · intro _; exact Set.mem_univ w
    · intro _
      rw [DFA.mem_accepts]
      obtain ⟨X, hXw, hXeq⟩ := hnoOverflow w
      have hwA : w ∈ A.language := hUniv ▸ Set.mem_univ w
      obtain ⟨c, hcA, hacc⟩ := hwA
      change D.eval w ∈ D.accept
      rw [hXw]
      exact ⟨c, Finset.mem_coe.mp (hXeq.symm ▸ hcA), hacc⟩
  · intro hDUniv
    exact Set.eq_univ_of_subset (truncatedPowersetDA_accepts_subset A M) hDUniv

end URA

end Cslib.Automata.Register
