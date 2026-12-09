/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.NestedEqualitySplits

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Multi-register determinization (`NRA ∩ co-NRA = DRA`) for nested equality atoms

Section 9 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) conjectures that Theorem 1 (`NRA ∩ co-NRA =
DRA` for multi-register nondeterministic automata without guessing) extends from equality atoms to
oligomorphic `ω`-stable atoms, such as the nested equality atoms `(ℕ², =₁, =)` of Section 2.

Combining the two-sorted imaginary support system `dclSystem_nestedEq` (`NestedEqualitySplits`),
the abstract `DclSystem` split bounds (`ImaginarySplits`), and homogeneous bounded-subsupport
Myhill–Nerode synthesis (`HomogeneousSynthesis`, `NestedEqualitySynthesis`), this module confirms
that conjecture for nested equality atoms, both qualitatively and with explicit elementary register
and control-state bounds:

* `hasAtMostOrbits_nerodeClass_of_complementary_nras_nestedEq`: explicit elementary orbit bound
  `nestedNerodeOrbitBound` and real pair-support bound on every Myhill–Nerode class of `L` when `L`
  and `Lᶜ` are recognized by arbitrary multi-register NRAs over `(Atom₁ × Atom₂, =₁, =)`.
* `nra_and_coNra_imp_dra_nestedEq`, `nra_and_coNra_imp_dra_nestedEq_nat`: **Section 9 Conjecture
  for nested equality atoms** — if a data language `L` and its complement `Lᶜ` are recognized by
  nondeterministic register automata (with arbitrary register counts, without guessing) over
  `(Atom₁ × Atom₂, =₁, =)` (with `Atom₁`, `Atom₂` infinite and `S` finite), then both `L` and `Lᶜ`
  are recognized by syntactic deterministic register automata.
* `exists_dra_of_complementary_nras_nestedEq`: **quantitative multi-register determinization** with
  explicit elementary bounds on both the register count `r` and control-state count `n`.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2, 5, 6, and 9, Theorem 1 and
  Section 9 Conjecture.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Explicit elementary bounds for nested equality determinization -/

/-- Combined configuration-orbit bound `n₁ * (r₁² + 1) ^ r₁ + n₂ * (r₂² + 1) ^ r₂` for two register
automata with `(n₁, r₁)` and `(n₂, r₂)` states and registers over nested equality atoms. -/
def nestedPairOrbitBound (n₁ r₁ n₂ r₂ : ℕ) : ℕ :=
  n₁ * (r₁ * r₁ + 1) ^ r₁ + n₂ * (r₂ * r₂ + 1) ^ r₂

/-- The bound `dclSplitOrbitBound (fun N => N + N * N) l d` with
`l := nestedPairOrbitBound n₁ r₁ n₂ r₂` and `d := 2 * max r₁ r₂`;
`hasAtMostOrbits_nerodeClass_of_complementary_nras_nestedEq` shows it bounds the number of
`RelAut`-orbits of Myhill–Nerode classes. -/
def nestedNerodeOrbitBound (n₁ r₁ n₂ r₂ : ℕ) : ℕ :=
  let l := nestedPairOrbitBound n₁ r₁ n₂ r₂
  let d := 2 * max r₁ r₂
  dclSplitOrbitBound (fun N => N + N * N) l d

/-- Elementary register budget `max 1 (splitSupportBound (2 * d) l d)` with
`l := nestedPairOrbitBound n₁ r₁ n₂ r₂` and `d := 2 * max r₁ r₂` for the synthesized deterministic
register automaton over nested equality atoms. -/
def nestedDetRegisterBound (n₁ r₁ n₂ r₂ : ℕ) : ℕ :=
  let l := nestedPairOrbitBound n₁ r₁ n₂ r₂
  let d := 2 * max r₁ r₂
  max 1 (splitSupportBound (2 * d) l d)

/-- Elementary control-state bound
`nestedNerodeOrbitBound n₁ r₁ n₂ r₂ * (4 * r * r + 1) ^ (2 * r)` with
`r := nestedDetRegisterBound n₁ r₁ n₂ r₂`, shown by `exists_dra_of_complementary_nras_nestedEq` to
bound the states of the synthesized deterministic register automaton. -/
def nestedDetStateBound (n₁ r₁ n₂ r₂ : ℕ) : ℕ :=
  let K := nestedNerodeOrbitBound n₁ r₁ n₂ r₂
  let r := nestedDetRegisterBound n₁ r₁ n₂ r₂
  K * (4 * r * r + 1) ^ (2 * r)

/-! ### Orbit-finiteness and bounded supports of Myhill–Nerode classes -/

/-- **Explicit Myhill–Nerode orbit and support bounds over nested equality atoms.** Let `Atom₁` and
`Atom₂` be infinite and `Q₁`, `Q₂` finite. If NRAs `A` (`r₁` registers) and `B` (`r₂` registers)
over `(Atom₁ × Atom₂, =₁, =)` recognize `L` and `Lᶜ`, then `L` is equivariant, its Myhill–Nerode
quotient has at most `nestedNerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂` orbits, and every
Myhill–Nerode class admits a real pair support of size at most
`nestedDetRegisterBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂`. -/
theorem hasAtMostOrbits_nerodeClass_of_complementary_nras_nestedEq
    {Atom₁ Atom₂ S Q₁ Q₂ : Type*} [Infinite Atom₁] [Infinite Atom₂]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ} {L : Language (S × (Atom₁ × Atom₂))}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₁ r₁)
    (B : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₂ r₂)
    (hAL : A.language = L) (hBL : B.language = Lᶜ) :
    ∃ hL : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) L,
      HasAtMostOrbits (RelAut (nestedEqStructure Atom₁ Atom₂))
        (Set.univ : Set (DataNerodeClass L hL))
        (nestedNerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) ∧
      ∀ q : DataNerodeClass L hL, ∃ P : Finset (Atom₁ × Atom₂),
        P.card ≤ nestedDetRegisterBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂ ∧
        MulAction.Supports (RelAut (nestedEqStructure Atom₁ Atom₂))
          (P : Set (Atom₁ × Atom₂)) q := by
  classical
  have hL_eqv : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) L := by
    rw [← hAL]
    exact A.language_equivariant
  have hLc_eqv : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) Lᶜ := by
    rw [← hBL]
    exact B.language_equivariant
  refine ⟨hL_eqv, ?_⟩
  let sys := dclSystem_nestedEq Atom₁ Atom₂
  let cfgToFS : Config Q₁ (Atom₁ × Atom₂) r₁ ⊕ Config Q₂ (Atom₁ × Atom₂) r₂ →
      DclFSSet (RelAut (nestedEqStructure Atom₁ Atom₂))
        (NestedImag Atom₁ Atom₂) (DataWord S (Atom₁ × Atom₂))
    | .inl c => configNestedFSSet A c
    | .inr c => configNestedFSSet B c
  have hcfgToFS_eqv : ∀ (g : RelAut (nestedEqStructure Atom₁ Atom₂))
      (c : Config Q₁ (Atom₁ × Atom₂) r₁ ⊕ Config Q₂ (Atom₁ × Atom₂) r₂),
      cfgToFS (g • c) = g • cfgToFS c := by
    intro g c
    cases c with
    | inl c => exact configNestedFSSet_smul A g c
    | inr c => exact configNestedFSSet_smul B g c
  let ℱ := Set.range cfgToFS
  have hℱinv : ∀ g : RelAut (nestedEqStructure Atom₁ Atom₂), ∀ {F}, F ∈ ℱ → g • F ∈ ℱ := by
    rintro g _ ⟨c, rfl⟩
    exact ⟨g • c, hcfgToFS_eqv g c⟩
  let l : ℕ := nestedPairOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
  let d : ℕ := 2 * max r₁ r₂
  have hCorb : HasAtMostOrbits (RelAut (nestedEqStructure Atom₁ Atom₂))
      (Set.univ : Set (Config Q₁ (Atom₁ × Atom₂) r₁ ⊕ Config Q₂ (Atom₁ × Atom₂) r₂)) l := by
    have hsum := (hasAtMostOrbits_config_nestedEq Q₁ Atom₁ Atom₂ r₁).sum
      (hasAtMostOrbits_config_nestedEq Q₂ Atom₁ Atom₂ r₂)
    have huniv : (Sum.inl '' (Set.univ : Set (Config Q₁ (Atom₁ × Atom₂) r₁)) ∪
        Sum.inr '' (Set.univ : Set (Config Q₂ (Atom₁ × Atom₂) r₂))) = Set.univ := by
      ext c; cases c <;> simp
    rwa [huniv] at hsum
  have hℱorb : HasAtMostOrbits (RelAut (nestedEqStructure Atom₁ Atom₂)) ℱ l := by
    simpa [ℱ, Set.image_univ] using hCorb.image hcfgToFS_eqv
  have hℱdim : ∀ F ∈ ℱ, (sys.dclSupp F).card ≤ d := by
    rintro _ ⟨c, rfl⟩
    cases c with
    | inl c =>
      exact (card_dclSupp_configNestedFSSet_le A c).trans
        (Nat.mul_le_mul_left 2 (le_max_left r₁ r₂))
    | inr c =>
      exact (card_dclSupp_configNestedFSSet_le B c).trans
        (Nat.mul_le_mul_left 2 (le_max_right r₁ r₂))
  have hSplitsOrb := sys.hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  have hwordSplit : ∀ v : List (S × (Atom₁ × Atom₂)),
      IsSplit (DclFSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
      rw [Set.disjoint_left]
      exact fun _ hw₁ hw₂ => hw₂ hw₁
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
        exact ⟨configNestedFSSet A c, ⟨Sum.inl c, rfl⟩, rfl⟩
      · ext w
        rw [← hAL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (A.leftQuotient_language v)
        change (w.toList ∈ A.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ A.reachable v,
            (A.configLang c : Set (List (S × (Atom₁ × Atom₂))))) at hq
        rw [hq]
        constructor
        · intro hw
          obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
          exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩
        · intro hw
          obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
          exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (A.configLang c),
            Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (B.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configNestedFSSet B c, ⟨Sum.inr c, rfl⟩, rfl⟩
      · ext w
        rw [← hBL, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (B.leftQuotient_language v)
        change (w.toList ∈ B.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ B.reachable v,
            (B.configLang c : Set (List (S × (Atom₁ × Atom₂))))) at hq
        rw [hq]
        constructor
        · intro hw
          obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
          exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩
        · intro hw
          obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
          exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (B.configLang c),
            Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩
  let toSplit : DataNerodeClass L hL_eqv →
      Set (DataWord S (Atom₁ × Atom₂)) × Set (DataWord S (Atom₁ × Atom₂)) := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (fun u v huv => by
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z; exact not_congr ((nerodeRel_iff.mp huv) z)
        rw [h1, h2]) q.toNerode
  have htoSplit_eqv : ∀ (g : RelAut (nestedEqStructure Atom₁ Atom₂))
      (q : DataNerodeClass L hL_eqv), toSplit (g • q) = g • toSplit q := by
    intro g q
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × (Atom₁ × Atom₂))),
          IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) K →
          DataWord.ofLang (K.leftQuotient (actWord g v)) =
            g • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK
        ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK g⁻¹ (actWord g v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hLc_eqv)
  have htoSplit_fst_inj : Function.Injective (Prod.fst ∘ toSplit) := by
    rintro ⟨q₁⟩ ⟨q₂⟩ hEq
    induction q₁ using Quotient.inductionOn with
    | _ v₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ v₂ =>
        exact DataNerodeClass.ext (Quotient.sound (DataWord.ofLang_injective hEq))
  have htoSplit_inj : Set.InjOn toSplit (Set.univ : Set (DataNerodeClass L hL_eqv)) :=
    fun _ _ _ _ hEq => htoSplit_fst_inj (congrArg Prod.fst hEq)
  have htoSplit_mem : ∀ q : DataNerodeClass L hL_eqv,
      IsSplit (DclFSSet.carrier '' ℱ) (toSplit q).1 (toSplit q).2 := by
    rintro ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v => exact hwordSplit v
  have hNerodeOrb : HasAtMostOrbits (RelAut (nestedEqStructure Atom₁ Atom₂))
      (Set.univ : Set (DataNerodeClass L hL_eqv))
      (nestedNerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) :=
    hSplitsOrb.of_injOn htoSplit_eqv (fun q _ => htoSplit_mem q) htoSplit_inj
      (fun _ _ _ => Set.mem_univ _)
  refine ⟨hNerodeOrb, fun q => ?_⟩
  obtain ⟨S, -, hScard, hSU, -⟩ := sys.splits_support_card_le hℱinv hℱorb hℱdim (htoSplit_mem q)
  obtain ⟨P, hPcard, hPU⟩ := realSupport_of_supports hSU
  refine ⟨P, (hPcard.trans hScard).trans (Nat.le_max_right 1 _), fun g hg => ?_⟩
  apply htoSplit_fst_inj
  change (toSplit (g • q)).1 = (toSplit q).1
  rw [htoSplit_eqv]
  exact hPU g hg

/-- **Orbit-finiteness of the Myhill–Nerode quotient over nested equality atoms.** Let `Atom₁` and
`Atom₂` be infinite and `Q₁`, `Q₂` finite. If NRAs `A` (`r₁` registers) and `B` (`r₂` registers)
over `(Atom₁ × Atom₂, =₁, =)` recognize `L` and `Lᶜ`, then `L` is equivariant and its
Myhill–Nerode quotient is orbit-finite. -/
theorem orbitFinite_nerodeClass_of_complementary_nras_nestedEq
    {Atom₁ Atom₂ S Q₁ Q₂ : Type*} [Infinite Atom₁] [Infinite Atom₂]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ} {L : Language (S × (Atom₁ × Atom₂))}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₁ r₁)
    (B : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₂ r₂)
    (hAL : A.language = L) (hBL : B.language = Lᶜ) :
    ∃ hL : IsEquivariantLang (RelAut (nestedEqStructure Atom₁ Atom₂)) L,
      OrbitFinite (RelAut (nestedEqStructure Atom₁ Atom₂)) (Atom₁ × Atom₂)
        (Set.univ : Set (DataNerodeClass L hL)) := by
  obtain ⟨hL, hOrb, -⟩ := hasAtMostOrbits_nerodeClass_of_complementary_nras_nestedEq A B hAL hBL
  refine ⟨hL, (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨_, hOrb⟩⟩

/-! ### Section 9 Conjecture for nested equality atoms -/

/-- **Section 9 Conjecture for nested equality atoms `(Atom₁ × Atom₂, =₁, =)`** (confirming the
conjecture of Klin, Lasota, and Toruńczyk, FoSSaCS 2021, Section 9, for nested equality atoms):
when `Atom₁` and `Atom₂` are infinite and the label set `S` is finite, if a data language `L` and
its complement `Lᶜ` are both recognized by nondeterministic register automata (with arbitrary
numbers of registers, without guessing), then both `L` and `Lᶜ` are recognized by syntactic
deterministic register automata. -/
theorem nra_and_coNra_imp_dra_nestedEq
    {Atom₁ Atom₂ S : Type*} [Infinite Atom₁] [Infinite Atom₂] [Finite S]
    {L : Language (S × (Atom₁ × Atom₂))}
    (hL : IsNRARecognizable (nestedEqStructure Atom₁ Atom₂) L)
    (hLc : IsNRARecognizable (nestedEqStructure Atom₁ Atom₂) Lᶜ) :
    IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) L ∧
      IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) Lᶜ := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_complementary_nras_nestedEq A B hAL hBL
  have hDRA : IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) L :=
    (draRecognizable_iff_orbitFinite_nerodeClass_nestedEq hEqv).mpr hOF
  exact ⟨hDRA, hDRA.compl⟩

/-- **`DRA = NRA ∩ co-NRA` over nested equality atoms `(Atom₁ × Atom₂, =₁, =)`** (the Section 9
Conjecture of Klin, Lasota, and Toruńczyk, FoSSaCS 2021, for nested equality atoms): when `Atom₁`
and `Atom₂` are infinite and `S` is finite, a data language `L` is recognized by a syntactic
deterministic register automaton if and only if both `L` and `Lᶜ` are recognized by
nondeterministic register automata (with arbitrary numbers of registers, without guessing). -/
theorem draRecognizable_iff_nra_and_coNra_nestedEq
    {Atom₁ Atom₂ S : Type*} [Infinite Atom₁] [Infinite Atom₂] [Finite S]
    {L : Language (S × (Atom₁ × Atom₂))} :
    IsDRARecognizable (nestedEqStructure Atom₁ Atom₂) L ↔
      IsNRARecognizable (nestedEqStructure Atom₁ Atom₂) L ∧
        IsNRARecognizable (nestedEqStructure Atom₁ Atom₂) Lᶜ :=
  ⟨fun h => ⟨h.toNRA, h.compl.toNRA⟩,
    fun ⟨hL, hLc⟩ => (nra_and_coNra_imp_dra_nestedEq hL hLc).1⟩

/-- **Section 9 Conjecture for `(ℕ × ℕ, =₁, =)`** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021,
Sections 2 and 9): for a finite label set `S`, if `L` and `Lᶜ` are recognized by nondeterministic
register automata over `(ℕ × ℕ, =₁, =)` (arbitrary register counts, without guessing), then both
`L` and `Lᶜ` are recognized by syntactic deterministic register automata. -/
theorem nra_and_coNra_imp_dra_nestedEq_nat
    {S : Type*} [Finite S] {L : Language (S × (ℕ × ℕ))}
    (hL : IsNRARecognizable (nestedEqStructure ℕ ℕ) L)
    (hLc : IsNRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ) :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ∧
      IsDRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ :=
  nra_and_coNra_imp_dra_nestedEq hL hLc

/-- **`DRA = NRA ∩ co-NRA` over `(ℕ × ℕ, =₁, =)`.** For a finite label set `S`, a data language
`L` over `S × (ℕ × ℕ)` is recognized by a syntactic deterministic register automaton if and only if
both `L` and `Lᶜ` are recognized by nondeterministic register automata (with arbitrary numbers of
registers, without guessing). -/
theorem draRecognizable_iff_nra_and_coNra_nestedEq_nat
    {S : Type*} [Finite S] {L : Language (S × (ℕ × ℕ))} :
    IsDRARecognizable (nestedEqStructure ℕ ℕ) L ↔
      IsNRARecognizable (nestedEqStructure ℕ ℕ) L ∧
        IsNRARecognizable (nestedEqStructure ℕ ℕ) Lᶜ :=
  draRecognizable_iff_nra_and_coNra_nestedEq

private theorem supports_mono_nested {G A X : Type*} [Group G] [MulAction G A] [MulAction G X]
    {S T : Finset A} (hST : S ⊆ T) {x : X} (hS : MulAction.Supports G (S : Set A) x) :
    MulAction.Supports G (T : Set A) x :=
  hS.mono (Finset.coe_subset.mpr hST)

private noncomputable def optAtomsNested {Atom : Type*} {r : ℕ}
    (regs : Fin r → Option Atom) : Finset Atom := by
  classical
  exact Finset.univ.biUnion fun i => match regs i with | none => ∅ | some a => {a}

private theorem mem_optAtomsNested_iff {Atom : Type*} {r : ℕ}
    {regs : Fin r → Option Atom} {a : Atom} :
    a ∈ optAtomsNested regs ↔ ∃ i : Fin r, regs i = some a := by
  classical
  unfold optAtomsNested
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩; cases hr : regs i with
    | none => rw [hr] at hi; exact absurd hi (Finset.notMem_empty _)
    | some b =>
      rw [hr] at hi
      exact ⟨i, hr.trans (congrArg some (Finset.mem_singleton.mp hi).symm)⟩
  · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; exact Finset.mem_singleton_self a⟩

private theorem optAtomsNested_smul {G Atom : Type*} [Group G] [MulAction G Atom]
    {r : ℕ} (g : G) (regs : Fin r → Option Atom) :
    optAtomsNested (g • regs) = by classical exact (optAtomsNested regs).image (g • ·) := by
  classical
  ext a
  rw [mem_optAtomsNested_iff, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change (regs i).map (g • ·) = some a at hi
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact ⟨b, mem_optAtomsNested_iff.mpr ⟨i, hb⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi⟩ := mem_optAtomsNested_iff.mp hb
    exact ⟨i, by change (regs i).map (g • ·) = some (g • b); rw [hi]; rfl⟩

/-- **Quantitative multi-register determinization over nested equality atoms.** Given concrete
complementary NRAs `A` (`r₁` registers) and `B` (`r₂` registers) over `(Atom₁ × Atom₂, =₁, =)`
with `Atom₁` and `Atom₂` infinite, `S` finite, and finite state types `Q₁` and `Q₂`, some syntactic
deterministic register automaton on states `Fin n` recognizes `L`, using
`nestedDetRegisterBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂` registers and
`n ≤ nestedDetStateBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂` control states. -/
theorem exists_dra_of_complementary_nras_nestedEq
    {Atom₁ Atom₂ S Q₁ Q₂ : Type*} [Infinite Atom₁] [Infinite Atom₂] [Finite S]
    [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ} {L : Language (S × (Atom₁ × Atom₂))}
    (A : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₁ r₁)
    (B : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S Q₂ r₂)
    (hAL : A.language = L) (hBL : B.language = Lᶜ) :
    let r := nestedDetRegisterBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
    ∃ n ≤ nestedDetStateBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂,
      ∃ D : RegisterAutomaton (nestedEqStructure Atom₁ Atom₂) S (Fin n) r,
        D.IsDeterministic ∧ D.language = L := by
  classical
  let M := nestedEqStructure Atom₁ Atom₂
  let G := RelAut M
  let K := nestedNerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
  let r := nestedDetRegisterBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  obtain ⟨hL, ⟨reps, hreps_card, -, hcov⟩, hPbound⟩ :=
    hasAtMostOrbits_nerodeClass_of_complementary_nras_nestedEq A B hAL hBL
  choose suppRep hsuppRep_card hsuppRep using fun o : ↥reps => hPbound o.1
  let orbOf (y : DataNerodeClass L hL) : ↥reps :=
    ⟨Classical.choose (hcov y (Set.mem_univ _)),
      (Classical.choose_spec (hcov y (Set.mem_univ _))).1⟩
  let permOf (y : DataNerodeClass L hL) : G :=
    Classical.choose (Classical.choose_spec (hcov y (Set.mem_univ _))).2
  have hpermOf (y : DataNerodeClass L hL) : permOf y • (orbOf y).1 = y :=
    Classical.choose_spec (Classical.choose_spec (hcov y (Set.mem_univ _))).2
  have hsub := hasSubsupports_nestedEqStructure Atom₁ Atom₂
  have hcompress : ∀ (y : DataNerodeClass L hL) (T : Finset (Atom₁ × Atom₂)),
      MulAction.Supports G (T : Set (Atom₁ × Atom₂)) y →
      ∃ S' ⊆ T, S'.card ≤ r ∧ MulAction.Supports G (S' : Set (Atom₁ × Atom₂)) y := by
    intro y T hT
    let U : Finset (Atom₁ × Atom₂) := (suppRep (orbOf y)).image (permOf y • ·)
    have hU : MulAction.Supports G (U : Set (Atom₁ × Atom₂)) y := by
      rw [← hpermOf y]
      exact supports_image_smul (hsuppRep (orbOf y)) (permOf y)
    have hUcard : U.card = (suppRep (orbOf y)).card :=
      Finset.card_image_of_injective _ (MulAction.injective (permOf y))
    obtain ⟨S', hS'sub, hS'card, hcl⟩ := hsub U T
    exact ⟨S', hS'sub, hS'card.trans (hUcard ▸ hsuppRep_card (orbOf y)),
      supports_of_mem_closure_stabilizers hU hT hcl⟩
  let SupPair := { p : (Fin r → Option (Atom₁ × Atom₂)) × DataNerodeClass L hL //
    MulAction.Supports G (optAtomsNested p.1 : Set (Atom₁ × Atom₂)) p.2 }
  let instAct : MulAction G SupPair :=
    { smul := fun π p => ⟨π • p.1, by
        change MulAction.Supports G
          ((optAtomsNested (π • p.1.1) : Finset (Atom₁ × Atom₂)) : Set (Atom₁ × Atom₂))
          (π • p.1.2)
        rw [optAtomsNested_smul]
        exact (supports_image_smul p.2 π).mono (by simp)⟩
      one_smul := fun p => Subtype.ext (one_smul _ p.1)
      mul_smul := fun π σ p => Subtype.ext (mul_smul π σ p.1) }
  let _ : MulAction G SupPair := instAct
  let Q := MulAction.orbitRel.Quotient G SupPair
  -- Bound `Q` by `K * (4 * r² + 1) ^ (2 * r)` via `Config Unit (Atom₁ × Atom₂) (2 * r)`.
  have hQcard : ∃ (hQ : Fintype Q),
      @Fintype.card Q hQ ≤ nestedDetStateBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂ := by
    obtain ⟨cfgReps, hcfgReps_card, -, hcfgCov⟩ :=
      hasAtMostOrbits_config_nestedEq Unit Atom₁ Atom₂ (2 * r)
    have hcfgBound : cfgReps.card ≤ (4 * r * r + 1) ^ (2 * r) := by
      have h1 : Nat.card Unit * ((2 * r) * (2 * r) + 1) ^ (2 * r) = (4 * r * r + 1) ^ (2 * r) := by
        rw [Nat.card_unique, one_mul]
        congr 2; ring
      exact hcfgReps_card.trans_eq h1
    let enumSupp (o : ↥reps) : Fin (suppRep o).card ≃ ↥(suppRep o) :=
      Fintype.equivOfCardEq (by simp)
    let pack (o : ↥reps) (p : SupPair) : Config Unit (Atom₁ × Atom₂) (2 * r) :=
      ⟨(), fun j : Fin (2 * r) =>
        if hj : j.1 < r then p.1.1 ⟨j.1, hj⟩
        else if hk : j.1 - r < (suppRep o).card then
          some (permOf p.1.2 • (enumSupp o ⟨j.1 - r, hk⟩).1)
        else none⟩
    have hfiber : ∀ o : ↥reps,
        ∃ (hf : Fintype { q : Q // orbOf (Quotient.out q).1.2 = o }),
          @Fintype.card _ hf ≤ (4 * r * r + 1) ^ (2 * r) := by
      intro o
      let toOrb (x : { q : Q // orbOf (Quotient.out q).1.2 = o }) : ↥cfgReps :=
        let c := pack o (Quotient.out x.1)
        ⟨Classical.choose (hcfgCov c (Set.mem_univ _)),
          (Classical.choose_spec (hcfgCov c (Set.mem_univ _))).1⟩
      have htoOrb_inj : Function.Injective toOrb := by
        intro x₁ x₂ hEq
        let p₁ := Quotient.out x₁.1
        let p₂ := Quotient.out x₂.1
        let c₁ := pack o p₁
        let c₂ := pack o p₂
        obtain ⟨g₁, hg₁⟩ := (Classical.choose_spec (hcfgCov c₁ (Set.mem_univ _))).2
        obtain ⟨g₂, hg₂⟩ := (Classical.choose_spec (hcfgCov c₂ (Set.mem_univ _))).2
        have hrepEq : Classical.choose (hcfgCov c₁ (Set.mem_univ _)) =
            Classical.choose (hcfgCov c₂ (Set.mem_univ _)) := congrArg Subtype.val hEq
        dsimp only at hg₁ hg₂
        rw [hrepEq] at hg₁
        let π : G := g₁ * g₂⁻¹
        have hπc : π • c₂ = c₁ := by
          dsimp only [π]
          rw [mul_smul, ← hg₂, inv_smul_smul, hg₁]
        have hregs : π • p₂.1.1 = p₁.1.1 := by
          funext i
          have hj := congrFun (congrArg Config.regs hπc) ⟨i.1, by omega⟩
          change (c₂.regs ⟨i.1, _⟩).map (π • ·) = c₁.regs ⟨i.1, _⟩ at hj
          change Option.map (π • ·) (p₂.1.1 i) = p₁.1.1 i
          simpa [c₁, c₂, pack, i.2] using hj
        have hy : π • p₂.1.2 = p₁.1.2 := by
          have h1 : permOf p₁.1.2 • o.1 = p₁.1.2 := by rw [← x₁.2]; exact hpermOf p₁.1.2
          have h2 : permOf p₂.1.2 • o.1 = p₂.1.2 := by rw [← x₂.2]; exact hpermOf p₂.1.2
          rw [← h1, ← h2, ← mul_smul]
          refine smul_eq_smul_of_agree_on_support (hsuppRep o) fun z hz => ?_
          let idx := (enumSupp o).symm ⟨z, hz⟩
          have hlt : r + idx.1 < 2 * r := by
            have hle := hsuppRep_card o
            change (suppRep o).card ≤ r at hle
            omega
          have hj := congrFun (congrArg Config.regs hπc) ⟨r + idx.1, hlt⟩
          change (c₂.regs ⟨r + idx.1, hlt⟩).map (π • ·) = c₁.regs ⟨r + idx.1, hlt⟩ at hj
          have hnlt : ¬(r + idx.1 < r) := by omega
          have hsub_eq : r + idx.1 - r = idx.1 := by omega
          simp only [c₁, c₂, pack, hnlt, ↓reduceDIte, hsub_eq, idx.2, Option.map_some,
            Option.some.injEq] at hj
          change (π * permOf p₂.1.2) • z = permOf p₁.1.2 • z
          rw [mul_smul]
          simpa [idx] using hj
        apply Subtype.ext
        rw [← Quotient.out_eq x₁.1, ← Quotient.out_eq x₂.1]
        exact Quotient.sound ⟨π, Subtype.ext (Prod.ext hregs hy)⟩
      let hf : Fintype { q : Q // orbOf (Quotient.out q).1.2 = o } :=
        Fintype.ofInjective toOrb htoOrb_inj
      refine ⟨hf, ?_⟩
      calc @Fintype.card _ hf ≤ Fintype.card ↥cfgReps :=
            @Fintype.card_le_of_injective _ _ hf _ toOrb htoOrb_inj
        _ = cfgReps.card := Fintype.card_coe _
        _ ≤ (4 * r * r + 1) ^ (2 * r) := hcfgBound
    choose hf hcard_f using hfiber
    let _ : ∀ o : ↥reps, Fintype { q : Q // orbOf (Quotient.out q).1.2 = o } := hf
    let eqv : (Σ o : ↥reps, { q : Q // orbOf (Quotient.out q).1.2 = o }) ≃ Q :=
      { toFun := fun s => s.2.1
        invFun := fun q => ⟨orbOf (Quotient.out q).1.2, ⟨q, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl
        right_inv := fun _ => rfl }
    let hQ : Fintype Q := Fintype.ofEquiv _ eqv
    refine ⟨hQ, ?_⟩
    calc @Fintype.card Q hQ
        = Fintype.card (Σ o : ↥reps, { q : Q // orbOf (Quotient.out q).1.2 = o }) :=
          (Fintype.card_congr eqv).symm
      _ = ∑ o : ↥reps, @Fintype.card _ (hf o) := Fintype.card_sigma
      _ ≤ ∑ _o : ↥reps, (4 * r * r + 1) ^ (2 * r) := Finset.sum_le_sum fun o _ => hcard_f o
      _ = reps.card * (4 * r * r + 1) ^ (2 * r) := by simp
      _ ≤ K * (4 * r * r + 1) ^ (2 * r) := Nat.mul_le_mul_right _ hreps_card
  obtain ⟨hQ, hQle⟩ := hQcard
  let _ : Fintype Q := hQ
  -- Synthesize `D` on `Q` with `r` registers, then reindex `Q ≃ Fin (Fintype.card Q)`.
  let rep (q : Q) : SupPair := Quotient.out q
  let regs₀ (q : Q) : Fin r → Option (Atom₁ × Atom₂) := (rep q).1.1
  let y₀ (q : Q) : DataNerodeClass L hL := (rep q).1.2
  have hy₀ (q : Q) : MulAction.Supports G
      ((optAtomsNested (regs₀ q) : Finset (Atom₁ × Atom₂)) : Set (Atom₁ × Atom₂)) (y₀ q) :=
    (rep q).2
  let pInit : SupPair := ⟨(fun _ => none, DataNerodeClass.mkClass (hL := hL) []), fun _ _ => rfl⟩
  let q₀ : Q := ⟦pInit⟧
  let defSet (q : Q) : Finset (Fin r) := Finset.univ.filter fun i => (regs₀ q i).isSome
  let dq (q : Q) : ℕ := (defSet q).card
  let enumDef (q : Q) : Fin (dq q) ≃ ↥(defSet q) := Fintype.equivOfCardEq (by simp [dq])
  let embDef (q : Q) (j : Fin (dq q)) : Fin r := (enumDef q j).1
  let vec₀ (q : Q) (j : Fin (dq q)) : Atom₁ × Atom₂ :=
    (regs₀ q (embDef q j)).get (Finset.mem_filter.mp (enumDef q j).2).2
  have hregs₀_emb (q : Q) (j : Fin (dq q)) : regs₀ q (embDef q j) = some (vec₀ q j) :=
    (Option.some_get _).symm
  have hmem_vec₀ (q : Q) : ∀ z ∈ optAtomsNested (regs₀ q), ∃ j : Fin (dq q), vec₀ q j = z := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_optAtomsNested_iff.mp hz
    have hiDef : i ∈ defSet q := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩
    let j : Fin (dq q) := (enumDef q).symm ⟨i, hiDef⟩
    refine ⟨j, ?_⟩
    have h1 : regs₀ q (embDef q j) = some z := by simpa [embDef, j] using hi
    exact Option.some.inj ((hregs₀_emb q j).symm.trans h1)
  have hsmul_regs₀_eq (q : Q) {π πt : G}
      (hvec : ∀ j : Fin (dq q), πt • vec₀ q j = π • vec₀ q j) :
      πt • regs₀ q = π • regs₀ q := by
    funext i
    by_cases hi : (regs₀ q i).isSome
    · have hiDef : i ∈ defSet q := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      let j : Fin (dq q) := (enumDef q).symm ⟨i, hiDef⟩
      have hemb : embDef q j = i := by simp [embDef, j]
      have hr : regs₀ q i = some (vec₀ q j) := hemb ▸ hregs₀_emb q j
      change Option.map (πt • ·) (regs₀ q i) = Option.map (π • ·) (regs₀ q i)
      rw [hr]
      exact congrArg some (hvec j)
    · have hnone : regs₀ q i = none := Option.not_isSome_iff_eq_none.mp hi
      change Option.map (πt • ·) (regs₀ q i) = Option.map (π • ·) (regs₀ q i)
      simp [hnone]
  have hstepData : ∀ (q : Q) (s : S) (b : Atom₁ × Atom₂),
      ∃ (st : Option (Fin r)) (p' : SupPair),
        p'.1.1 = Config.update (regs₀ q) st b ∧ p'.1.2 = (y₀ q).step (s, b) := by
    intro q s b
    let y' := (y₀ q).step (s, b)
    have hsupp1 : MulAction.Supports G
        ((insert b (optAtomsNested (regs₀ q)) : Finset (Atom₁ × Atom₂)) :
          Set (Atom₁ × Atom₂)) y' :=
      DataNerodeClass.supports_step (hy₀ q) s b
    obtain ⟨S', hS'sub, hS'card, hS'supp⟩ := hcompress y' _ hsupp1
    by_cases hcase : b ∈ S' ∧ b ∉ optAtomsNested (regs₀ q)
    · have hErSub : S'.erase b ⊆ optAtomsNested (regs₀ q) := fun z hz =>
        Or.resolve_left (Finset.mem_insert.mp (hS'sub (Finset.mem_erase.mp hz).2))
          (Finset.mem_erase.mp hz).1
      have hslot : ∀ z : ↥(S'.erase b), ∃ i : Fin r, regs₀ q i = some z.1 :=
        fun z => mem_optAtomsNested_iff.mp (hErSub z.2)
      let slotOf (z : ↥(S'.erase b)) : Fin r := Classical.choose (hslot z)
      have hslotOf (z : ↥(S'.erase b)) : regs₀ q (slotOf z) = some z.1 :=
        Classical.choose_spec (hslot z)
      let kept : Finset (Fin r) := Finset.univ.image slotOf
      have hkept_lt : kept.card < (Finset.univ : Finset (Fin r)).card := by
        have hbpos : 0 < S'.card := Finset.card_pos.mpr ⟨b, hcase.1⟩
        calc kept.card ≤ (Finset.univ : Finset ↥(S'.erase b)).card := Finset.card_image_le
          _ = (S'.erase b).card := by simp
          _ = S'.card - 1 := Finset.card_erase_of_mem hcase.1
          _ < S'.card := Nat.sub_lt hbpos Nat.zero_lt_one
          _ ≤ r := hS'card
          _ = (Finset.univ : Finset (Fin r)).card := by simp
      have hexFree : ∃ i : Fin r, i ∉ kept := by
        by_contra hAll; push Not at hAll
        exact not_lt_of_ge (Finset.card_le_card fun i _ => hAll i) hkept_lt
      let iStar : Fin r := Classical.choose hexFree
      have hiStar : iStar ∉ kept := Classical.choose_spec hexFree
      let regs' := Config.update (regs₀ q) (some iStar) b
      have hS'sub_regs' : S' ⊆ optAtomsNested regs' := by
        intro z hz
        by_cases hzb : z = b
        · subst hzb; exact mem_optAtomsNested_iff.mpr ⟨iStar, by simp [regs', Config.update]⟩
        · have hzEr : z ∈ S'.erase b := Finset.mem_erase.mpr ⟨hzb, hz⟩
          let idx := slotOf ⟨z, hzEr⟩
          have hne : idx ≠ iStar := fun hEq =>
            hiStar (hEq ▸ Finset.mem_image_of_mem slotOf (Finset.mem_univ _))
          exact mem_optAtomsNested_iff.mpr ⟨idx, by
            simp [regs', Config.update, Function.update_of_ne hne, idx, hslotOf]⟩
      exact ⟨some iStar, ⟨(regs', y'), supports_mono_nested hS'sub_regs' hS'supp⟩, rfl, rfl⟩
    · have hS'sub_old : S' ⊆ optAtomsNested (regs₀ q) := fun z hz => by
        rcases Finset.mem_insert.mp (hS'sub hz) with rfl | hzOld
        · by_contra hnot
          exact hcase ⟨hz, hnot⟩
        · exact hzOld
      exact ⟨none, ⟨(regs₀ q, y'), supports_mono_nested hS'sub_old hS'supp⟩, rfl, rfl⟩
  let stOf (q : Q) (s : S) (b : Atom₁ × Atom₂) : Option (Fin r) :=
    Classical.choose (hstepData q s b)
  let nextPair (q : Q) (s : S) (b : Atom₁ × Atom₂) : SupPair :=
    Classical.choose (Classical.choose_spec (hstepData q s b))
  have hnextPair (q : Q) (s : S) (b : Atom₁ × Atom₂) :=
    Classical.choose_spec (Classical.choose_spec (hstepData q s b))
  have holigo := oligomorphic_nestedEqStructure Atom₁ Atom₂
  have hguards := qfOrbitGuards_nestedEqStructure Atom₁ Atom₂
  let T (q : Q) := MulAction.orbitRel.Quotient G
    ((Fin (dq q) → Atom₁ × Atom₂) × (Atom₁ × Atom₂))
  let cls (q : Q) (b : Atom₁ × Atom₂) : T q := ⟦(vec₀ q, b)⟧
  have _ : ∀ q : Q, Finite (T q) := fun q => holigo.finite_orbitRel_prod (dq q)
  let Idx := Σ q : Q, S × { z : T q // ∃ b : Atom₁ × Atom₂, cls q b = z }
  have _ : Finite Idx := inferInstance
  let bOf (q : Q) (z : { z : T q // ∃ b : Atom₁ × Atom₂, cls q b = z }) : Atom₁ × Atom₂ :=
    Classical.choose z.2
  have hbOf (q : Q) (z : { z : T q // ∃ b : Atom₁ × Atom₂, cls q b = z }) :
      cls q (bOf q z) = z.1 := Classical.choose_spec z.2
  let guardOf (q : Q) (b : Atom₁ × Atom₂) : QFFormula NestedEqSig (dq q) :=
    Classical.choose (hguards (dq q) (vec₀ q) b)
  have hguardOf (q : Q) (b : Atom₁ × Atom₂)
      (reg' : Fin (dq q) → Atom₁ × Atom₂) (x' : Atom₁ × Atom₂) :
      QFFormula.evalTotal M reg' x' (guardOf q b) ↔
        ∃ π : G, π • vec₀ q = reg' ∧ π • b = x' :=
    Classical.choose_spec (hguards (dq q) (vec₀ q) b) reg' x'
  let mkRule (p : Idx) : TransitionRule Q S NestedEqSig r :=
    let q := p.1
    let s := p.2.1
    let b := bOf q p.2.2
    ⟨q, s, (guardOf q b).rename (embDef q), stOf q s b, ⟦nextPair q s b⟧⟩
  let D₀ : RegisterAutomaton M S Q r :=
    { init := {q₀}
      accept := { q | y₀ q ∈ DataNerodeClass.Accepting L hL }
      rules := Set.range mkRule
      rules_finite := Set.finite_range _ }
  have hD₀det : D₀.IsDeterministic := by
    refine ⟨⟨q₀, rfl, fun _ h => h⟩, ?_⟩
    rintro t₁ ⟨⟨q₁, s₁, z₁⟩, rfl⟩ t₂ ⟨⟨q₂, s₂, z₂⟩, rfl⟩ hsrc hlab hsat
    change q₁ = q₂ at hsrc
    change s₁ = s₂ at hlab
    subst hsrc; subst hlab
    obtain ⟨reg, x, h1, h2⟩ := hsat
    change QFFormula.evalTotal M reg x ((guardOf q₁ (bOf q₁ z₁)).rename (embDef q₁)) at h1
    change QFFormula.evalTotal M reg x ((guardOf q₁ (bOf q₁ z₂)).rename (embDef q₁)) at h2
    rw [QFFormula.evalTotal_rename] at h1 h2
    obtain ⟨π₁, hv₁, hb₁⟩ := (hguardOf _ _ _ _).mp h1
    obtain ⟨π₂, hv₂, hb₂⟩ := (hguardOf _ _ _ _).mp h2
    have hz : z₁ = z₂ := by
      apply Subtype.ext
      rw [← hbOf q₁ z₁, ← hbOf q₁ z₂]
      apply Quotient.sound
      refine ⟨π₁⁻¹ * π₂, ?_⟩
      change ((π₁⁻¹ * π₂) • vec₀ q₁, (π₁⁻¹ * π₂) • bOf q₁ z₂) = (vec₀ q₁, bOf q₁ z₁)
      rw [mul_smul, mul_smul, hv₂, hb₂, ← hv₁, ← hb₁, inv_smul_smul, inv_smul_smul]
    subst hz
    exact ⟨rfl, rfl⟩
  have hinv : ∀ w : List (S × (Atom₁ × Atom₂)),
      ∃ c ∈ D₀.reachable w, ∃ π : G,
        π • regs₀ c.state = c.regs ∧ π • y₀ c.state = DataNerodeClass.mkClass (hL := hL) w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q₀)
      change g • pInit = rep q₀ at hg
      have hπ : g⁻¹ • rep q₀ = pInit := by rw [← hg, inv_smul_smul]
      exact ⟨Config.init q₀, ⟨q₀, rfl, .nil _⟩, g⁻¹,
        congrArg (fun p : SupPair => p.1.1) hπ,
        congrArg (fun p : SupPair => p.1.2) hπ⟩
    | append_singleton w p ih =>
      obtain ⟨c, ⟨q₁, hq₁, hrun⟩, π, hπregs, hπy⟩ := ih
      rcases p with ⟨s, a⟩
      let q : Q := c.state
      let zz : { z : T q // ∃ b : Atom₁ × Atom₂, cls q b = z } := ⟨cls q (π⁻¹ • a), π⁻¹ • a, rfl⟩
      let b : Atom₁ × Atom₂ := bOf q zz
      obtain ⟨g, hg⟩ := Quotient.exact (hbOf q zz)
      have hgv : g • vec₀ q = vec₀ q := congrArg Prod.fst hg
      have hgb : g • (π⁻¹ • a) = b := congrArg Prod.snd hg
      let πt : G := π * g⁻¹
      have hπt_vec : ∀ j : Fin (dq q), πt • vec₀ q j = π • vec₀ q j := by
        intro j
        have hj : g • vec₀ q j = vec₀ q j := congrFun hgv j
        change π • (g⁻¹ • vec₀ q j) = π • vec₀ q j
        rw [inv_smul_eq_iff.mpr hj.symm]
      have hπt_regs : πt • regs₀ q = c.regs := (hsmul_regs₀_eq q hπt_vec).trans hπregs
      have hπt_agree : ∀ z ∈ optAtomsNested (regs₀ q), πt • z = π • z := by
        intro z hz
        obtain ⟨j, rfl⟩ := hmem_vec₀ q z hz
        exact hπt_vec j
      have hπt_b : πt • b = a := by
        change π • (g⁻¹ • b) = a
        rw [← hgb, inv_smul_smul, smul_inv_smul]
      let pidx : Idx := ⟨q, s, zz⟩
      let t := mkRule pidx
      have ht : t ∈ D₀.rules := ⟨pidx, rfl⟩
      have hregs_emb : ∀ j : Fin (dq q), c.regs (embDef q j) = some (π • vec₀ q j) := by
        intro j
        rw [← hπregs]
        change Option.map (π • ·) (regs₀ q (embDef q j)) = some (π • vec₀ q j)
        rw [hregs₀_emb q j]; rfl
      have hguard : QFFormula.evalPartial M c.regs a t.guard := by
        refine ⟨?_, ?_⟩
        · intro i hi
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (QFFormula.usedRegs_rename_subset _ _ hi)
          rw [hregs_emb j]; rfl
        · change QFFormula.evalTotal M (fun i => (c.regs i).getD a) a
            ((guardOf q b).rename (embDef q))
          rw [QFFormula.evalTotal_rename]
          have hcomp : ((fun i => (c.regs i).getD a) ∘ embDef q) = π • vec₀ q := by
            funext j
            change (c.regs (embDef q j)).getD a = π • vec₀ q j
            rw [hregs_emb j]; rfl
          rw [hcomp]
          exact (hguardOf q b _ _).mpr ⟨πt, funext hπt_vec, hπt_b⟩
      let c' : Config Q (Atom₁ × Atom₂) r := ⟨t.dst, Config.update c.regs t.store a⟩
      have hstep : D₀.Step c (s, a) c' := ⟨t, ht, rfl, rfl, rfl, hguard, rfl⟩
      obtain ⟨g', hg'⟩ := Quotient.exact (Quotient.out_eq (⟦nextPair q s b⟧ : Q))
      change g' • nextPair q s b = rep ⟦nextPair q s b⟧ at hg'
      let τ : G := g'⁻¹
      have hτ : τ • rep ⟦nextPair q s b⟧ = nextPair q s b := by rw [← hg', inv_smul_smul]
      have hπt_y : πt • y₀ q = DataNerodeClass.mkClass (hL := hL) w := by
        rw [← hπy]
        exact smul_eq_smul_of_agree_on_support (hy₀ q) hπt_agree
      refine ⟨c', ⟨q₁, hq₁, hrun.append (.cons hstep (.nil c'))⟩, πt * τ, ?_, ?_⟩
      · change (πt * τ) • regs₀ ⟦nextPair q s b⟧ = Config.update c.regs (stOf q s b) a
        rw [mul_smul]
        have h1 : τ • regs₀ ⟦nextPair q s b⟧ = (nextPair q s b).1.1 :=
          congrArg (fun p : SupPair => p.1.1) hτ
        rw [h1, (hnextPair q s b).1, ← Config.update_smul, hπt_regs, hπt_b]
      · change (πt * τ) • y₀ ⟦nextPair q s b⟧ = DataNerodeClass.mkClass (w ++ [(s, a)])
        rw [mul_smul]
        have h1 : τ • y₀ ⟦nextPair q s b⟧ = (nextPair q s b).1.2 :=
          congrArg (fun p : SupPair => p.1.2) hτ
        rw [h1, (hnextPair q s b).2, ← DataNerodeClass.step_equivariant, hπt_y]
        simp [actLetter, hπt_b]
  have hD₀lang : D₀.language = L := by
    ext w
    obtain ⟨c, hc, π, -, hπy⟩ := hinv w
    constructor
    · rintro ⟨c', hc', hacc⟩
      have hceq : c' = c :=
        RegisterAutomaton.reachable_subsingleton_of_isDeterministic hD₀det w hc' hc
      rw [hceq] at hacc
      have hacc' : π • y₀ c.state ∈ DataNerodeClass.Accepting L hL := by
        rw [← DataNerodeClass.accepting_equivariant (hL := hL) π]
        exact Set.smul_mem_smul_set hacc
      rw [hπy] at hacc'
      exact (DataNerodeClass.mkClass_mem_accepting w).mp hacc'
    · intro hw
      refine ⟨c, hc, ?_⟩
      have hacc' : π • y₀ c.state ∈ DataNerodeClass.Accepting L hL := by
        rw [hπy]
        exact (DataNerodeClass.mkClass_mem_accepting w).mpr hw
      rw [← DataNerodeClass.accepting_equivariant (hL := hL) π] at hacc'
      change y₀ c.state ∈ DataNerodeClass.Accepting L hL
      exact Set.smul_mem_smul_set_iff.mp hacc'
  let e : Q ≃ Fin (@Fintype.card Q hQ) := @Fintype.equivFin Q hQ
  exact ⟨@Fintype.card Q hQ, hQle, D₀.reindex e, D₀.isDeterministic_reindex e hD₀det,
    (D₀.language_reindex e).trans hD₀lang⟩

end Cslib.Automata.Register
