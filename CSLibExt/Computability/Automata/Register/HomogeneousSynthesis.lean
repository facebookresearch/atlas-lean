/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.SupportedSynthesis

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Homogeneous atom structures and bounded-subsupport synthesis for Theorem 3

This module completes the structural Myhill–Nerode synthesis behind Theorem 3 of Klin, Lasota,
and Toruńczyk (FoSSaCS 2021, citing Bojańczyk, Klin, and Lasota, LMCS 2014, Theorems 3.8 and 6.4)
in two directions:

1. **Model-theoretic homogeneity over a finite relational vocabulary (`Homogeneous`):**
   every partial relational isomorphism on a finite set of atoms extends to an automorphism of `M`.
   When the vocabulary `(Σ k, Sig k)` is finite (Section 2 of the paper), `Homogeneous M`
   automatically implies both `Oligomorphic M` (`Homogeneous.oligomorphic`) and quantifier-free
   definability of tuple orbits (`Homogeneous.qfOrbitGuards`).
2. **Synthesis without least supports (`HasSubsupports`, `HasBoundedSubsupports`):**
   least supports (`SupportIntersection`) exist for equality atoms and dense linear orders, but fail
   for Section 2's third canonical domain, nested equality atoms `(ℕ², =₁, =)`. Syntactic
   deterministic register synthesis does not require least supports: it suffices that any finite
   support `S` of an element that also admits a support `U` contains a subsupport `S' ⊆ S` of
   bounded cardinality `S'.card ≤ B U.card`.

## Main definitions

* `SameDiagram M u v`: two indexed families of atoms satisfy the same equality and atomic
  `Sig`-relations.
* `IsPartialIso M S f`: an injective map `f : S → Atom` preserving all `Sig`-relations.
* `Homogeneous M`: every finite partial isomorphism of `M` extends to an automorphism `RelAut M`.
* `HasSubsupports G A`, `HasBoundedSubsupports G A`: stabilizer-based subsupport compression without
  requiring supports to be closed under intersection.

## Main results

* `Homogeneous.oligomorphic`: over a finite vocabulary, every homogeneous structure is oligomorphic.
* `Homogeneous.qfOrbitGuards`: over a finite vocabulary, every homogeneous structure has
  quantifier-free orbit guards.
* `draRecognizable_iff_orbitFinite_nerodeClass_of_boundedSubsupports`: **Theorem 3** under
  `Oligomorphic M`, `QFOrbitGuards M`, and `HasBoundedSubsupports (RelAut M) Atom`.
* `draRecognizable_iff_orbitFinite_nerodeClass_of_homogeneous`: **Theorem 3** for homogeneous
  structures over a finite vocabulary with bounded subsupports.
* `oneNra_and_coOneNra_imp_dra_of_boundedSubsupports` and
  `oneNra_and_coOneNra_imp_dra_of_homogeneous_subsupports`: **Theorem 2** corollaries.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Sections 2, 4, 5, and 8, Theorems 2 and 3.
* M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*, Log. Methods Comput.
  Sci. 10(3), 2014, Theorems 3.8 and 6.4, Section 9.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Model-theoretic homogeneity and finite vocabularies -/

section Homogeneity

variable {Sig : ℕ → Type*} {Atom : Type*}

/-- Two indexed families `u, v : ι → Atom` have the *same quantifier-free atomic diagram* in `M`
if they satisfy the same coordinate equalities and the same `Sig`-relations. -/
def SameDiagram (M : RelStructure Sig Atom) {ι : Type*} (u v : ι → Atom) : Prop :=
  (∀ i j : ι, u i = u j ↔ v i = v j) ∧
    ∀ (k : ℕ) (R : Sig k) (args : Fin k → ι), M.interp R (u ∘ args) ↔ M.interp R (v ∘ args)

/-- A map `f : S → Atom` on a finite subset `S : Finset Atom` is a *partial isomorphism* of `M` if
it is injective and preserves and reflects all relations of `Sig`. -/
def IsPartialIso (M : RelStructure Sig Atom) (S : Finset Atom) (f : S → Atom) : Prop :=
  Function.Injective f ∧
    ∀ (k : ℕ) (R : Sig k) (args : Fin k → S),
      M.interp R (fun j => (args j).1) ↔ M.interp R (fun j => f (args j))

/-- A relational structure `M` is *homogeneous* (ultrahomogeneous) if every partial isomorphism
defined on a finite subset of `Atom` extends to an automorphism in `RelAut M`. -/
def Homogeneous (M : RelStructure Sig Atom) : Prop :=
  ∀ (S : Finset Atom) (f : S → Atom), IsPartialIso M S f →
    ∃ π : RelAut M, ∀ a : S, π • a.1 = f a

/-- Under `Homogeneous M`, any two finite tuples with the same atomic diagram lie in the same
`RelAut M`-orbit. -/
theorem Homogeneous.exists_relAut_of_sameDiagram {M : RelStructure Sig Atom} (hM : Homogeneous M)
    {n : ℕ} {u v : Fin n → Atom} (hdiag : SameDiagram M u v) :
    ∃ π : RelAut M, π • u = v := by
  classical
  let S : Finset Atom := Finset.univ.image u
  have hmem : ∀ a : S, ∃ i : Fin n, u i = a.1 := fun a => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp a.2
    exact ⟨i, hi⟩
  let idx : S → Fin n := fun a => Classical.choose (hmem a)
  have hidx : ∀ a : S, u (idx a) = a.1 := fun a => Classical.choose_spec (hmem a)
  let f : S → Atom := fun a => v (idx a)
  have hf_val : ∀ i : Fin n, f ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ = v i := by
    intro i
    let a : S := ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    exact (hdiag.1 (idx a) i).mp (hidx a)
  have hf_iso : IsPartialIso M S f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      have huv : u (idx a) = u (idx b) := (hdiag.1 (idx a) (idx b)).mpr hab
      exact Subtype.ext ((hidx a).symm.trans (huv.trans (hidx b)))
    · intro k R args
      have h1 : (fun j => (args j).1) = u ∘ (idx ∘ args) := funext fun j => (hidx (args j)).symm
      have h2 : (fun j => f (args j)) = v ∘ (idx ∘ args) := rfl
      rw [h1, h2]
      exact hdiag.2 k R (idx ∘ args)
  obtain ⟨π, hπ⟩ := hM S f hf_iso
  refine ⟨π, funext fun i => ?_⟩
  change π • u i = v i
  rw [← hf_val i]
  exact hπ ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- Characterization of `Homogeneous M` in terms of finite tuples with the same diagram. -/
theorem homogeneous_iff_forall_sameDiagram {M : RelStructure Sig Atom} :
    Homogeneous M ↔ ∀ (n : ℕ) (u v : Fin n → Atom), SameDiagram M u v →
      ∃ π : RelAut M, π • u = v := by
  classical
  refine ⟨fun hM _ _ _ hd => hM.exists_relAut_of_sameDiagram hd, fun h S f hf => ?_⟩
  let e : Fin S.card ≃ S := Fintype.equivOfCardEq (by simp)
  let u : Fin S.card → Atom := fun i => (e i).1
  let v : Fin S.card → Atom := fun i => f (e i)
  have hdiag : SameDiagram M u v := by
    refine ⟨fun i j => ?_, fun k R args => hf.2 k R (e ∘ args)⟩
    exact ⟨fun hij => congrArg f (Subtype.ext hij), fun hij => congrArg Subtype.val (hf.1 hij)⟩
  obtain ⟨π, hπ⟩ := h S.card u v hdiag
  refine ⟨π, fun a => ?_⟩
  have ha := congrFun hπ (e.symm a)
  change π • (e (e.symm a)).1 = f (e (e.symm a)) at ha
  simpa only [Equiv.apply_symm_apply] using ha

/-- Pure equality structures `(Atom, =)` are homogeneous. -/
theorem homogeneous_eqStructure (Atom : Type*) : Homogeneous (eqStructure Atom) := by
  classical
  intro S f hf
  let fTotal : Atom → Atom := fun a => if h : a ∈ S then f ⟨a, h⟩ else a
  have hinj : Set.InjOn fTotal (S : Set Atom) := by
    intro a ha b hb hEq
    have haS : a ∈ S := Finset.mem_coe.mp ha
    have hbS : b ∈ S := Finset.mem_coe.mp hb
    simp only [fTotal, haS, hbS, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (hf.1 hEq)
  obtain ⟨π, -, hπ⟩ := exists_finPerm_fixing_of_injOn (C := (∅ : Finset Atom))
    (Finset.disjoint_empty_right S) hinj (fun _ _ h => Finset.notMem_empty _ h)
  refine ⟨(RelAut.eqAutEquivPerm Atom).symm π.1, fun a => ?_⟩
  have h1 : π.1 a.1 = fTotal a.1 := hπ a.1 a.2
  change π.1 a.1 = f a
  simpa only [fTotal, a.2, ↓reduceDIte] using h1

/-- Finite-vocabulary instance for the empty signature `eqSig` of equality atoms. -/
instance : Finite (Σ k, eqSig k) := by
  have : IsEmpty (Σ k, eqSig k) := ⟨fun ⟨_, R⟩ => nomatch R⟩
  infer_instance

/-- Over a finite relational vocabulary `(Σ k, Sig k)`, every homogeneous structure is
oligomorphic. -/
theorem Homogeneous.oligomorphic {M : RelStructure Sig Atom} [Finite (Σ k, Sig k)]
    (hM : Homogeneous M) : Oligomorphic M := by
  classical
  intro n
  let _ : Fintype (Σ k, Sig k) := Fintype.ofFinite (Σ k, Sig k)
  let AtomTest := (Fin n × Fin n) ⊕ (Σ p : (Σ k, Sig k), Fin p.1 → Fin n)
  let _ : Fintype AtomTest := inferInstance
  let _ : Finite (AtomTest → Prop) := inferInstance
  let diag (u : Fin n → Atom) : AtomTest → Prop := fun t =>
    match t with
    | Sum.inl (i, j) => u i = u j
    | Sum.inr ⟨⟨_, R⟩, args⟩ => M.interp R (u ∘ args)
  have hdiag_orb : ∀ (u v : Fin n → Atom),
      MulAction.orbitRel (RelAut M) (Fin n → Atom) u v → diag u = diag v := by
    rintro u v ⟨π, rfl⟩
    funext t
    apply propext
    cases t with
    | inl ij =>
      change π.toEquiv (v ij.1) = π.toEquiv (v ij.2) ↔ v ij.1 = v ij.2
      exact π.toEquiv.injective.eq_iff
    | inr p =>
      rcases p with ⟨⟨_, R⟩, args⟩
      change M.interp R (fun i => π • v (args i)) ↔ M.interp R (v ∘ args)
      exact π.map_rel_iff R (v ∘ args)
  let liftDiag : MulAction.orbitRel.Quotient (RelAut M) (Fin n → Atom) → (AtomTest → Prop) :=
    Quotient.lift diag hdiag_orb
  refine Finite.of_injective liftDiag ?_
  intro q₁ q₂ hEq
  refine Quotient.inductionOn₂ q₁ q₂ (fun u v huv => ?_) hEq
  have huv' : diag u = diag v := huv
  have hsame : SameDiagram M v u := by
    refine ⟨fun i j => ?_, fun k R args => ?_⟩
    · have h := congrFun huv' (Sum.inl (i, j))
      exact eq_iff_iff.mp h.symm
    · have h := congrFun huv' (Sum.inr ⟨⟨k, R⟩, args⟩)
      exact eq_iff_iff.mp h.symm
  obtain ⟨π, hπ⟩ := hM.exists_relAut_of_sameDiagram hsame
  exact Quotient.sound ⟨π, hπ⟩

/-- Over a finite relational vocabulary `(Σ k, Sig k)`, every homogeneous structure has
quantifier-free orbit guards. -/
theorem Homogeneous.qfOrbitGuards {M : RelStructure Sig Atom} [Finite (Σ k, Sig k)]
    (hM : Homogeneous M) : QFOrbitGuards M := by
  classical
  intro n reg x
  let _ : Fintype (Σ k, Sig k) := Fintype.ofFinite (Σ k, Sig k)
  let V := Option (Fin n)
  let TestV := (V × V) ⊕ (Σ p : (Σ k, Sig k), Fin p.1 → V)
  let atomForm : TestV → QFFormula Sig n
    | Sum.inl (u, v) => .eq u v
    | Sum.inr ⟨⟨_, R⟩, args⟩ => .rel R args
  let litForm (t : TestV) : QFFormula Sig n :=
    if QFFormula.evalTotal M reg x (atomForm t) then atomForm t else .neg (atomForm t)
  let φ : QFFormula Sig n := QFFormula.bigAnd ((Finset.univ : Finset TestV).toList.map litForm)
  refine ⟨φ, fun reg' x' => ?_⟩
  constructor
  · intro hφ
    rw [QFFormula.evalTotal_bigAnd] at hφ
    have hiff : ∀ t : TestV,
        QFFormula.evalTotal M reg' x' (atomForm t) ↔ QFFormula.evalTotal M reg x (atomForm t) := by
      intro t
      have ht : QFFormula.evalTotal M reg' x' (litForm t) :=
        hφ (litForm t) (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩)
      by_cases h0 : QFFormula.evalTotal M reg x (atomForm t)
      · simp only [litForm, h0, ↓reduceIte] at ht
        exact ⟨fun _ => h0, fun _ => ht⟩
      · simp only [litForm, h0, ↓reduceIte, QFFormula.evalTotal] at ht
        exact ⟨fun h1 => absurd h1 ht, fun h1 => absurd h1 h0⟩
    let toV : Fin (n + 1) → V := Fin.cases none some
    let u : Fin (n + 1) → Atom := fun i => QFFormula.evalVar reg x (toV i)
    let v : Fin (n + 1) → Atom := fun i => QFFormula.evalVar reg' x' (toV i)
    have hsame : SameDiagram M u v := by
      refine ⟨fun i j => (hiff (Sum.inl (toV i, toV j))).symm, fun k R args => ?_⟩
      exact (hiff (Sum.inr ⟨⟨k, R⟩, toV ∘ args⟩)).symm
    obtain ⟨π, hπ⟩ := hM.exists_relAut_of_sameDiagram hsame
    refine ⟨π, funext fun i => ?_, ?_⟩
    · have hi := congrFun hπ i.succ
      simpa [u, v, toV, QFFormula.evalVar] using hi
    · have h0 := congrFun hπ 0
      simpa [u, v, toV, QFFormula.evalVar] using h0
  · rintro ⟨π, rfl, rfl⟩
    rw [QFFormula.evalTotal_aut, QFFormula.evalTotal_bigAnd]
    intro ψ hψ
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hψ
    by_cases h0 : QFFormula.evalTotal M reg x (atomForm t) <;>
      simp [litForm, h0, QFFormula.evalTotal]

end Homogeneity

/-! ### Bounded subsupports without least supports -/

section Subsupports

/-- `G` acting on `A` has *exact subsupports* if for any finite sets `U, S : Finset A`, there is a
subset `S' ⊆ S` with `S'.card ≤ U.card` whose pointwise stabilizer lies in the subgroup generated
by the pointwise stabilizers of `U` and of `S`. -/
def HasSubsupports (G A : Type*) [Group G] [MulAction G A] : Prop :=
  ∀ (U S : Finset A), ∃ S' ⊆ S, S'.card ≤ U.card ∧
    ∀ π : G, (∀ a ∈ S', π • a = a) →
      π ∈ Subgroup.closure ({σ : G | ∀ a ∈ U, σ • a = a} ∪ {σ : G | ∀ a ∈ S, σ • a = a})

/-- `G` acting on `A` has *bounded subsupports* if there is a bound `B : ℕ → ℕ` such that for any
finite sets `U, S : Finset A`, some `S' ⊆ S` with `S'.card ≤ B U.card` has pointwise stabilizer in
the subgroup generated by the pointwise stabilizers of `U` and of `S`. -/
def HasBoundedSubsupports (G A : Type*) [Group G] [MulAction G A] : Prop :=
  ∃ B : ℕ → ℕ, ∀ (U S : Finset A), ∃ S' ⊆ S, S'.card ≤ B U.card ∧
    ∀ π : G, (∀ a ∈ S', π • a = a) →
      π ∈ Subgroup.closure ({σ : G | ∀ a ∈ U, σ • a = a} ∪ {σ : G | ∀ a ∈ S, σ • a = a})

/-- Exact subsupports give bounded subsupports with `B = id`. -/
theorem HasSubsupports.hasBoundedSubsupports {G A : Type*} [Group G] [MulAction G A]
    (h : HasSubsupports G A) : HasBoundedSubsupports G A :=
  ⟨id, h⟩

/-- `SupportIntersection` implies `HasSubsupports` via `S' = U ∩ S`. -/
theorem SupportIntersection.hasSubsupports {G A : Type*} [Group G] [MulAction G A]
    (h : SupportIntersection G A) : HasSubsupports G A := by
  classical
  intro U S
  refine ⟨U ∩ S, Finset.inter_subset_right, Finset.card_le_card Finset.inter_subset_left, ?_⟩
  intro π hπ
  exact h U S π fun a haU haS => hπ a (Finset.mem_inter.mpr ⟨haU, haS⟩)

/-- `SupportIntersection` implies `HasBoundedSubsupports`. -/
theorem SupportIntersection.hasBoundedSubsupports {G A : Type*} [Group G] [MulAction G A]
    (h : SupportIntersection G A) : HasBoundedSubsupports G A :=
  HasSubsupports.hasBoundedSubsupports (SupportIntersection.hasSubsupports h)

/-- Transfer stabilizer inclusion to finite supports on any `G`-set `X`. -/
theorem supports_of_mem_closure_stabilizers {G A X : Type*} [Group G] [MulAction G A]
    [MulAction G X] {U S S' : Finset A} {x : X}
    (hU : MulAction.Supports G (U : Set A) x) (hS : MulAction.Supports G (S : Set A) x)
    (hcl : ∀ π : G, (∀ a ∈ S', π • a = a) →
      π ∈ Subgroup.closure ({σ : G | ∀ a ∈ U, σ • a = a} ∪ {σ : G | ∀ a ∈ S, σ • a = a})) :
    MulAction.Supports G (S' : Set A) x := by
  intro π hπ
  have hmem := hcl π fun a ha => hπ (Finset.mem_coe.mpr ha)
  clear hπ
  induction hmem using Subgroup.closure_induction with
  | mem σ hσ =>
    rcases hσ with hσ | hσ
    · exact hU σ fun {a} ha => hσ a (Finset.mem_coe.mp ha)
    · exact hS σ fun {a} ha => hσ a (Finset.mem_coe.mp ha)
  | one => exact one_smul G x
  | mul _ _ _ _ ih₁ ih₂ => rw [mul_smul, ih₂, ih₁]
  | inv _ _ ih => rw [inv_smul_eq_iff, ih]

/-- Monotonicity of finite supports under subset inclusion. -/
private theorem supports_mono {G A X : Type*} [Group G] [MulAction G A] [MulAction G X]
    {S T : Finset A} {x : X} (hsub : S ⊆ T) (hS : MulAction.Supports G (S : Set A) x) :
    MulAction.Supports G (T : Set A) x :=
  fun π hπ => hS π fun {_} ha => hπ (Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp ha)))

/-- Atoms stored in a partial register valuation `regs : Fin r → Option Atom`. -/
private noncomputable def optAtoms {Atom : Type*} {r : ℕ}
    (regs : Fin r → Option Atom) : Finset Atom := by
  classical
  exact Finset.univ.biUnion fun i => (regs i).toFinset

private theorem mem_optAtoms_iff {Atom : Type*} {r : ℕ}
    {regs : Fin r → Option Atom} {a : Atom} :
    a ∈ optAtoms regs ↔ ∃ i : Fin r, regs i = some a := by
  classical
  unfold optAtoms
  simp [Option.mem_def]

private theorem optAtoms_smul {G Atom : Type*} [Group G] [MulAction G Atom]
    {r : ℕ} (g : G) (regs : Fin r → Option Atom) :
    optAtoms (g • regs) = by classical exact (optAtoms regs).image (g • ·) := by
  classical
  ext a
  rw [mem_optAtoms_iff, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    change Option.map (g • ·) (regs i) = some a at hi
    cases hr : regs i with
    | none => simp [hr] at hi
    | some b =>
      simp only [hr, Option.map_some, Option.some.injEq] at hi
      exact ⟨b, mem_optAtoms_iff.mpr ⟨i, hr⟩, hi⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi⟩ := mem_optAtoms_iff.mp hb
    refine ⟨i, ?_⟩
    change Option.map (g • ·) (regs i) = some (g • b)
    simp [hi]

/-- Over an oligomorphic structure, pairs `(Fin r → Option Atom) × (Fin k → Atom)` have finitely
many `RelAut M`-orbits. -/
private theorem finite_orbitRel_option_prod_vec {Sig : ℕ → Type*} {Atom : Type*}
    {M : RelStructure Sig Atom} (holigo : Oligomorphic M) (r k : ℕ) :
    Finite (MulAction.orbitRel.Quotient (RelAut M)
      ((Fin r → Option Atom) × (Fin k → Atom))) := by
  classical
  by_cases hne : Nonempty Atom
  · obtain ⟨a₀⟩ := hne
    have _ := holigo (r + k)
    let Mask := Fin r → Bool
    let Pack := Mask × MulAction.orbitRel.Quotient (RelAut M) (Fin (r + k) → Atom)
    have _ : Finite Pack := inferInstance
    let build (m : Mask) (w : Fin (r + k) → Atom) : (Fin r → Option Atom) × (Fin k → Atom) :=
      (fun i => if m i then some (w (Fin.castAdd k i)) else none,
       fun j => w (Fin.natAdd r j))
    have hbuild_eqv : ∀ (m : Mask) (π : RelAut M) (w : Fin (r + k) → Atom),
        build m (π • w) = π • build m w := by
      intro m π w
      refine Prod.ext (funext fun i => ?_) (funext fun _ => rfl)
      by_cases hm : m i <;> simp [build, hm]
    let liftBuild : Pack →
        MulAction.orbitRel.Quotient (RelAut M) ((Fin r → Option Atom) × (Fin k → Atom)) :=
      fun p => Quotient.liftOn p.2 (fun w => ⟦build p.1 w⟧) fun w₁ w₂ ⟨π, hπ⟩ => by
        apply Quotient.sound
        refine ⟨π, ?_⟩
        change π • w₂ = w₁ at hπ
        change π • build p.1 w₂ = build p.1 w₁
        rw [← hbuild_eqv, hπ]
    refine Finite.of_surjective liftBuild ?_
    intro q
    induction q using Quotient.inductionOn with
    | _ p =>
      rcases p with ⟨regs, u⟩
      let m : Mask := fun i => (regs i).isSome
      let w : Fin (r + k) → Atom := Fin.addCases (fun i => (regs i).getD a₀) u
      refine ⟨(m, ⟦w⟧), ?_⟩
      change (⟦build m w⟧ : MulAction.orbitRel.Quotient (RelAut M) _) = ⟦(regs, u)⟧
      congr 1
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · dsimp only [build, m, w]
        rw [Fin.addCases_left]
        have hopt (o : Option Atom) : (if o.isSome = true then some (o.getD a₀) else none) = o := by
          cases o <;> rfl
        exact hopt (regs i)
      · dsimp only [build, w]
        exact Fin.addCases_right j
  · have : IsEmpty Atom := not_nonempty_iff.mp hne
    by_cases hk : k = 0
    · subst hk
      infer_instance
    · have : IsEmpty (Fin k → Atom) := ⟨fun f => isEmptyElim (f ⟨0, Nat.pos_of_ne_zero hk⟩)⟩
      infer_instance

/-- **Theorem 3 (reverse direction, bounded-subsupport synthesis):** over an oligomorphic
structure `M` with quantifier-free orbit guards and bounded subsupports, every equivariant data
language with an orbit-finite Myhill–Nerode quotient is recognized by a syntactic deterministic
register automaton. -/
theorem draRecognizable_of_orbitFinite_nerodeClass_of_boundedSubsupports
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    (hsub : HasBoundedSubsupports (RelAut M) Atom)
    {L : Language (S × Atom)} (hL : IsEquivariantLang (RelAut M) L)
    (hOF : OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hL))) :
    IsDRARecognizable M L := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨B, hB⟩ := hsub
  obtain ⟨_, reps, -, -, hcov⟩ :=
    (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mp hOF
  let suppRep (o : ↥reps) : Finset Atom :=
    Classical.choose (DataNerodeClass.exists_finite_support o.1)
  have hsuppRep (o : ↥reps) : MulAction.Supports (RelAut M) (suppRep o : Set Atom) o.1 :=
    Classical.choose_spec (DataNerodeClass.exists_finite_support o.1)
  let r : ℕ := max 1 (reps.attach.sup fun o => B (suppRep o).card)
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
  let orbOf (y : DataNerodeClass L hL) : ↥reps :=
    ⟨Classical.choose (hcov y (Set.mem_univ _)),
      (Classical.choose_spec (hcov y (Set.mem_univ _))).1⟩
  let permOf (y : DataNerodeClass L hL) : RelAut M :=
    Classical.choose (Classical.choose_spec (hcov y (Set.mem_univ _))).2
  have hpermOf (y : DataNerodeClass L hL) : permOf y • (orbOf y).1 = y :=
    Classical.choose_spec (Classical.choose_spec (hcov y (Set.mem_univ _))).2
  -- Every Nerode class admits subsupports of size at most `r` inside any finite support.
  have hcompress : ∀ (y : DataNerodeClass L hL) (T : Finset Atom),
      MulAction.Supports (RelAut M) (T : Set Atom) y →
      ∃ S' ⊆ T, S'.card ≤ r ∧ MulAction.Supports (RelAut M) (S' : Set Atom) y := by
    intro y T hT
    let U : Finset Atom := (suppRep (orbOf y)).image (permOf y • ·)
    have hU : MulAction.Supports (RelAut M) (U : Set Atom) y := by
      rw [← hpermOf y]
      exact supports_image_smul (hsuppRep (orbOf y)) (permOf y)
    have hUcard : U.card = (suppRep (orbOf y)).card :=
      Finset.card_image_of_injective _ (MulAction.injective (permOf y))
    obtain ⟨S', hS'sub, hS'card, hcl⟩ := hB U T
    refine ⟨S', hS'sub, hS'card.trans ?_, supports_of_mem_closure_stabilizers hU hT hcl⟩
    rw [hUcard]
    exact (Finset.le_sup (f := fun o : ↥reps => B (suppRep o).card)
      (Finset.mem_attach _ (orbOf y))).trans (Nat.le_max_right _ _)
  -- Supported `(register valuation, Nerode class)` pairs and their `RelAut M`-action.
  let SupPair := { p : (Fin r → Option Atom) × DataNerodeClass L hL //
    MulAction.Supports (RelAut M) (optAtoms p.1 : Set Atom) p.2 }
  let instAct : MulAction (RelAut M) SupPair :=
    { smul := fun π p => ⟨π • p.1, by
        change MulAction.Supports (RelAut M) (optAtoms (π • p.1.1) : Set Atom) (π • p.1.2)
        rw [optAtoms_smul]
        exact supports_image_smul p.2 π⟩
      one_smul := fun p => Subtype.ext (one_smul _ p.1)
      mul_smul := fun π σ p => Subtype.ext (mul_smul π σ p.1) }
  let _ : MulAction (RelAut M) SupPair := instAct
  let Q := MulAction.orbitRel.Quotient (RelAut M) SupPair
  -- `Q` is finite: partition `Q` by `orbOf (Quotient.out q).1.2`, then inject each fiber into a
  -- finite orbit quotient of `(Fin r → Option Atom) × (Fin k → Atom)`.
  have hQfin : Finite Q := by
    let enumSupp (o : ↥reps) : Fin (suppRep o).card ≃ ↥(suppRep o) :=
      Fintype.equivOfCardEq (by simp)
    let uRep (o : ↥reps) : Fin (suppRep o).card → Atom := fun j => (enumSupp o j).1
    have hfiber : ∀ o : ↥reps, Finite { q : Q // orbOf (Quotient.out q).1.2 = o } := by
      intro o
      have _ := finite_orbitRel_option_prod_vec holigo r (suppRep o).card
      let proj (x : { q : Q // orbOf (Quotient.out q).1.2 = o }) :
          MulAction.orbitRel.Quotient (RelAut M)
            ((Fin r → Option Atom) × (Fin (suppRep o).card → Atom)) :=
        let p := Quotient.out x.1
        ⟦(p.1.1, permOf p.1.2 • uRep o)⟧
      refine Finite.of_injective proj ?_
      intro x₁ x₂ hEq
      let p₁ := Quotient.out x₁.1
      let p₂ := Quotient.out x₂.1
      obtain ⟨π, hπ⟩ := Quotient.exact hEq
      have hregs : π • p₂.1.1 = p₁.1.1 := congrArg Prod.fst hπ
      have hu : π • (permOf p₂.1.2 • uRep o) = permOf p₁.1.2 • uRep o := congrArg Prod.snd hπ
      have hy : π • p₂.1.2 = p₁.1.2 := by
        have h1 : permOf p₁.1.2 • o.1 = p₁.1.2 := by rw [← x₁.2]; exact hpermOf p₁.1.2
        have h2 : permOf p₂.1.2 • o.1 = p₂.1.2 := by rw [← x₂.2]; exact hpermOf p₂.1.2
        rw [← h1, ← h2, ← mul_smul]
        refine smul_eq_smul_of_agree_on_support (hsuppRep o) fun z hz => ?_
        have hj := congrFun hu ((enumSupp o).symm ⟨z, hz⟩)
        change (π * permOf p₂.1.2) • (enumSupp o ((enumSupp o).symm ⟨z, hz⟩)).1 =
          permOf p₁.1.2 • (enumSupp o ((enumSupp o).symm ⟨z, hz⟩)).1 at hj
        simpa only [Equiv.apply_symm_apply] using hj
      apply Subtype.ext
      rw [← Quotient.out_eq x₁.1, ← Quotient.out_eq x₂.1]
      exact Quotient.sound ⟨π, Subtype.ext (Prod.ext hregs hy)⟩
    have _ := hfiber
    exact Finite.of_equiv (Σ o : ↥reps, { q : Q // orbOf (Quotient.out q).1.2 = o })
      { toFun := fun s => s.2.1
        invFun := fun q => ⟨orbOf (Quotient.out q).1.2, ⟨q, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl
        right_inv := fun _ => rfl }
  -- Representative extraction for each control state `q : Q`.
  let rep (q : Q) : SupPair := Quotient.out q
  let regs₀ (q : Q) : Fin r → Option Atom := (rep q).1.1
  let y₀ (q : Q) : DataNerodeClass L hL := (rep q).1.2
  have hy₀ (q : Q) : MulAction.Supports (RelAut M) (optAtoms (regs₀ q) : Set Atom) (y₀ q) :=
    (rep q).2
  -- Initial state corresponding to empty registers and `mkClass []`.
  let pInit : SupPair := ⟨(fun _ => none, DataNerodeClass.mkClass (hL := hL) []), fun _ _ => rfl⟩
  let q₀ : Q := ⟦pInit⟧
  -- Defined-register coordinates of `regs₀ q`.
  let defSet (q : Q) : Finset (Fin r) := Finset.univ.filter fun i => (regs₀ q i).isSome
  let d (q : Q) : ℕ := (defSet q).card
  let enumDef (q : Q) : Fin (d q) ≃ ↥(defSet q) := Fintype.equivOfCardEq (by simp [d])
  let embDef (q : Q) (j : Fin (d q)) : Fin r := (enumDef q j).1
  let vec₀ (q : Q) (j : Fin (d q)) : Atom :=
    (regs₀ q (embDef q j)).get (Finset.mem_filter.mp (enumDef q j).2).2
  have hregs₀_emb (q : Q) (j : Fin (d q)) : regs₀ q (embDef q j) = some (vec₀ q j) :=
    (Option.some_get _).symm
  have hmem_vec₀ (q : Q) : ∀ z ∈ optAtoms (regs₀ q), ∃ j : Fin (d q), vec₀ q j = z := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_optAtoms_iff.mp hz
    have hiDef : i ∈ defSet q := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hi]⟩
    let j : Fin (d q) := (enumDef q).symm ⟨i, hiDef⟩
    refine ⟨j, ?_⟩
    have h1 : regs₀ q (embDef q j) = some z := by simpa [embDef, j] using hi
    exact Option.some.inj ((hregs₀_emb q j).symm.trans h1)
  have hsmul_regs₀_eq (q : Q) {π πt : RelAut M}
      (hvec : ∀ j : Fin (d q), πt • vec₀ q j = π • vec₀ q j) :
      πt • regs₀ q = π • regs₀ q := by
    funext i
    by_cases hi : (regs₀ q i).isSome
    · have hiDef : i ∈ defSet q := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      let j : Fin (d q) := (enumDef q).symm ⟨i, hiDef⟩
      have hemb : embDef q j = i := by simp [embDef, j]
      have hr : regs₀ q i = some (vec₀ q j) := hemb ▸ hregs₀_emb q j
      change Option.map (πt • ·) (regs₀ q i) = Option.map (π • ·) (regs₀ q i)
      rw [hr]
      exact congrArg some (hvec j)
    · have hnone : regs₀ q i = none := Option.not_isSome_iff_eq_none.mp hi
      change Option.map (πt • ·) (regs₀ q i) = Option.map (π • ·) (regs₀ q i)
      simp [hnone]
  -- Register-update choice for stepping `(regs₀ q, y₀ q)` by `(s, b)`.
  have hstepData : ∀ (q : Q) (s : S) (b : Atom),
      ∃ (st : Option (Fin r)) (p' : SupPair),
        p'.1.1 = Config.update (regs₀ q) st b ∧ p'.1.2 = (y₀ q).step (s, b) := by
    intro q s b
    let y' := (y₀ q).step (s, b)
    have hsupp1 : MulAction.Supports (RelAut M)
        ((insert b (optAtoms (regs₀ q)) : Finset Atom) : Set Atom) y' :=
      DataNerodeClass.supports_step (hy₀ q) s b
    obtain ⟨S', hS'sub, hS'card, hS'supp⟩ := hcompress y' _ hsupp1
    by_cases hcase : b ∈ S' ∧ b ∉ optAtoms (regs₀ q)
    · have hErSub : S'.erase b ⊆ optAtoms (regs₀ q) := by
        intro z hz
        obtain ⟨hzb, hzS⟩ := Finset.mem_erase.mp hz
        exact Or.resolve_left (Finset.mem_insert.mp (hS'sub hzS)) hzb
      have hslot : ∀ z : ↥(S'.erase b), ∃ i : Fin r, regs₀ q i = some z.1 :=
        fun z => mem_optAtoms_iff.mp (hErSub z.2)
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
        by_contra hAll
        push Not at hAll
        exact not_lt_of_ge (Finset.card_le_card fun i _ => hAll i) hkept_lt
      let iStar : Fin r := Classical.choose hexFree
      have hiStar : iStar ∉ kept := Classical.choose_spec hexFree
      let regs' : Fin r → Option Atom := Config.update (regs₀ q) (some iStar) b
      have hS'sub_regs' : S' ⊆ optAtoms regs' := by
        intro z hz
        by_cases hzb : z = b
        · subst hzb
          exact mem_optAtoms_iff.mpr ⟨iStar, by simp [regs', Config.update]⟩
        · have hzEr : z ∈ S'.erase b := Finset.mem_erase.mpr ⟨hzb, hz⟩
          let idx := slotOf ⟨z, hzEr⟩
          have hne : idx ≠ iStar := fun hEq =>
            hiStar (hEq ▸ Finset.mem_image_of_mem slotOf (Finset.mem_univ _))
          refine mem_optAtoms_iff.mpr ⟨idx, ?_⟩
          simp [regs', Config.update, Function.update_of_ne hne, idx, hslotOf]
      exact ⟨some iStar, ⟨(regs', y'), supports_mono hS'sub_regs' hS'supp⟩, rfl, rfl⟩
    · have hS'sub_old : S' ⊆ optAtoms (regs₀ q) := by
        intro z hz
        rcases Finset.mem_insert.mp (hS'sub hz) with rfl | hzOld
        · by_contra hnot
          exact hcase ⟨hz, hnot⟩
        · exact hzOld
      exact ⟨none, ⟨(regs₀ q, y'), supports_mono hS'sub_old hS'supp⟩, rfl, rfl⟩
  let stOf (q : Q) (s : S) (b : Atom) : Option (Fin r) := Classical.choose (hstepData q s b)
  let nextPair (q : Q) (s : S) (b : Atom) : SupPair :=
    Classical.choose (Classical.choose_spec (hstepData q s b))
  have hnextPair (q : Q) (s : S) (b : Atom) :=
    Classical.choose_spec (Classical.choose_spec (hstepData q s b))
  -- One-point orbit guards over `vec₀ q`.
  let T (q : Q) := MulAction.orbitRel.Quotient (RelAut M) ((Fin (d q) → Atom) × Atom)
  let cls (q : Q) (b : Atom) : T q := ⟦(vec₀ q, b)⟧
  have _ : ∀ q : Q, Finite (T q) := fun q => holigo.finite_orbitRel_prod (d q)
  let Idx := Σ q : Q, S × { z : T q // ∃ b : Atom, cls q b = z }
  have _ : Finite Idx := inferInstance
  let bOf (q : Q) (z : { z : T q // ∃ b : Atom, cls q b = z }) : Atom := Classical.choose z.2
  have hbOf (q : Q) (z : { z : T q // ∃ b : Atom, cls q b = z }) : cls q (bOf q z) = z.1 :=
    Classical.choose_spec z.2
  let guardOf (q : Q) (b : Atom) : QFFormula Sig (d q) :=
    Classical.choose (hguards (d q) (vec₀ q) b)
  have hguardOf (q : Q) (b : Atom) (reg' : Fin (d q) → Atom) (x' : Atom) :
      QFFormula.evalTotal M reg' x' (guardOf q b) ↔
        ∃ π : RelAut M, π • vec₀ q = reg' ∧ π • b = x' :=
    Classical.choose_spec (hguards (d q) (vec₀ q) b) reg' x'
  let mkRule (p : Idx) : TransitionRule Q S Sig r :=
    let q := p.1
    let s := p.2.1
    let b := bOf q p.2.2
    ⟨q, s, (guardOf q b).rename (embDef q), stOf q s b, ⟦nextPair q s b⟧⟩
  let A : RegisterAutomaton M S Q r :=
    { init := {q₀}
      accept := { q | y₀ q ∈ DataNerodeClass.Accepting L hL }
      rules := Set.range mkRule
      rules_finite := Set.finite_range _ }
  have hAdet : A.IsDeterministic := by
    refine ⟨⟨q₀, rfl, fun _ h => h⟩, ?_⟩
    rintro t₁ ⟨⟨q₁, s₁, z₁⟩, rfl⟩ t₂ ⟨⟨q₂, s₂, z₂⟩, rfl⟩ hsrc hlab hsat
    change q₁ = q₂ at hsrc
    change s₁ = s₂ at hlab
    subst hsrc
    subst hlab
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
  have hinv : ∀ w : List (S × Atom),
      ∃ c ∈ A.reachable w, ∃ π : RelAut M,
        π • regs₀ c.state = c.regs ∧ π • y₀ c.state = DataNerodeClass.mkClass (hL := hL) w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q₀)
      change g • pInit = rep q₀ at hg
      have hπ : g⁻¹ • rep q₀ = pInit := by rw [← hg, inv_smul_smul]
      refine ⟨Config.init q₀, ⟨q₀, rfl, .nil _⟩, g⁻¹, ?_, ?_⟩
      · exact congrArg (fun p : SupPair => p.1.1) hπ
      · exact congrArg (fun p : SupPair => p.1.2) hπ
    | append_singleton w p ih =>
      obtain ⟨c, ⟨q₁, hq₁, hrun⟩, π, hπregs, hπy⟩ := ih
      rcases p with ⟨s, a⟩
      let q : Q := c.state
      let zz : { z : T q // ∃ b : Atom, cls q b = z } := ⟨cls q (π⁻¹ • a), π⁻¹ • a, rfl⟩
      let b : Atom := bOf q zz
      obtain ⟨g, hg⟩ := Quotient.exact (hbOf q zz)
      have hgv : g • vec₀ q = vec₀ q := congrArg Prod.fst hg
      have hgb : g • (π⁻¹ • a) = b := congrArg Prod.snd hg
      let πt : RelAut M := π * g⁻¹
      have hπt_vec : ∀ j : Fin (d q), πt • vec₀ q j = π • vec₀ q j := by
        intro j
        have hj : g • vec₀ q j = vec₀ q j := congrFun hgv j
        change π • (g⁻¹ • vec₀ q j) = π • vec₀ q j
        rw [inv_smul_eq_iff.mpr hj.symm]
      have hπt_regs : πt • regs₀ q = c.regs := (hsmul_regs₀_eq q hπt_vec).trans hπregs
      have hπt_agree : ∀ z ∈ optAtoms (regs₀ q), πt • z = π • z := by
        intro z hz
        obtain ⟨j, rfl⟩ := hmem_vec₀ q z hz
        exact hπt_vec j
      have hπt_b : πt • b = a := by
        change π • (g⁻¹ • b) = a
        rw [← hgb, inv_smul_smul, smul_inv_smul]
      let pidx : Idx := ⟨q, s, zz⟩
      let t := mkRule pidx
      have ht : t ∈ A.rules := ⟨pidx, rfl⟩
      have hregs_emb : ∀ j : Fin (d q), c.regs (embDef q j) = some (π • vec₀ q j) := by
        intro j
        rw [← hπregs]
        change Option.map (π • ·) (regs₀ q (embDef q j)) = some (π • vec₀ q j)
        rw [hregs₀_emb q j]
        rfl
      have hguard : QFFormula.evalPartial M c.regs a t.guard := by
        refine ⟨?_, ?_⟩
        · intro i hi
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (QFFormula.usedRegs_rename_subset _ _ hi)
          rw [hregs_emb j]
          rfl
        · change QFFormula.evalTotal M (fun i => (c.regs i).getD a) a
            ((guardOf q b).rename (embDef q))
          rw [QFFormula.evalTotal_rename]
          have hcomp : ((fun i => (c.regs i).getD a) ∘ embDef q) = π • vec₀ q := by
            funext j
            change (c.regs (embDef q j)).getD a = π • vec₀ q j
            rw [hregs_emb j]
            rfl
          rw [hcomp]
          exact (hguardOf q b _ _).mpr ⟨πt, funext hπt_vec, hπt_b⟩
      let c' : Config Q Atom r := ⟨t.dst, Config.update c.regs t.store a⟩
      have hstep : A.Step c (s, a) c' := ⟨t, ht, rfl, rfl, rfl, hguard, rfl⟩
      obtain ⟨g', hg'⟩ := Quotient.exact (Quotient.out_eq (⟦nextPair q s b⟧ : Q))
      change g' • nextPair q s b = rep ⟦nextPair q s b⟧ at hg'
      let τ : RelAut M := g'⁻¹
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
  have hAlang : A.language = L := by
    ext w
    obtain ⟨c, hc, π, -, hπy⟩ := hinv w
    constructor
    · rintro ⟨c', hc', hacc⟩
      have hceq : c' = c :=
        RegisterAutomaton.reachable_subsingleton_of_isDeterministic hAdet w hc' hc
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
  rw [← hAlang]
  exact isDRARecognizable_of_finite hr_pos A hAdet

/-- **Theorem 3** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021; Bojańczyk, Klin, and Lasota, LMCS
2014) under `Oligomorphic M`, `QFOrbitGuards M`, and `HasBoundedSubsupports`: an equivariant data
language is recognized by a syntactic deterministic register automaton if and only if its
Myhill–Nerode quotient is orbit-finite. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_of_boundedSubsupports
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    (hsub : HasBoundedSubsupports (RelAut M) Atom)
    {L : Language (S × Atom)} (hL : IsEquivariantLang (RelAut M) L) :
    IsDRARecognizable M L ↔
      OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hL)) := by
  constructor
  · intro hDRA
    obtain ⟨_, hOF⟩ := orbitFinite_nerodeClass_of_dra holigo hDRA
    exact hOF
  · exact draRecognizable_of_orbitFinite_nerodeClass_of_boundedSubsupports holigo hguards hsub hL

/-- **Theorem 3 for homogeneous structures over a finite vocabulary** (Bojańczyk, Klin, and
Lasota, LMCS 2014, Theorems 3.8 and 6.4): when `(Σ k, Sig k)` is finite, `M` is homogeneous, and
`RelAut M` has bounded subsupports, an equivariant data language is DRA-recognizable if and only
if its Myhill–Nerode quotient is orbit-finite. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass_of_homogeneous
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite (Σ k, Sig k)] [Finite S]
    {M : RelStructure Sig Atom} (hM : Homogeneous M)
    (hsub : HasBoundedSubsupports (RelAut M) Atom)
    {L : Language (S × Atom)} (hL : IsEquivariantLang (RelAut M) L) :
    IsDRARecognizable M L ↔
      OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hL)) :=
  draRecognizable_iff_orbitFinite_nerodeClass_of_boundedSubsupports
    hM.oligomorphic hM.qfOrbitGuards hsub hL

/-- **Theorem 2** under `AdmitsWQO M`, `Oligomorphic M`, `QFOrbitGuards M`, and
`HasBoundedSubsupports`. -/
theorem oneNra_and_coOneNra_imp_dra_of_boundedSubsupports
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite S] {M : RelStructure Sig Atom}
    (hwqo : AdmitsWQO M) (holigo : Oligomorphic M) (hguards : QFOrbitGuards M)
    (hsub : HasBoundedSubsupports (RelAut M) Atom) {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ := by
  obtain ⟨hEqv, hOF⟩ := oneNra_and_coOneNra_imp_orbitFinite_nerodeClass hwqo hL hLc
  have h := draRecognizable_of_orbitFinite_nerodeClass_of_boundedSubsupports
    holigo hguards hsub hEqv hOF
  exact ⟨h, h.compl⟩

/-- **Theorem 2** for homogeneous structures over a finite vocabulary admitting WQO and bounded
subsupports. -/
theorem oneNra_and_coOneNra_imp_dra_of_homogeneous_subsupports
    {Sig : ℕ → Type*} {Atom S : Type*} [Finite (Σ k, Sig k)] [Finite S]
    {M : RelStructure Sig Atom} (hM : Homogeneous M) (hwqo : AdmitsWQO M)
    (hsub : HasBoundedSubsupports (RelAut M) Atom) {L : Language (S × Atom)}
    (hL : IsOneNRARecognizable M L) (hLc : IsOneNRARecognizable M Lᶜ) :
    IsDRARecognizable M L ∧ IsDRARecognizable M Lᶜ :=
  oneNra_and_coOneNra_imp_dra_of_boundedSubsupports hwqo hM.oligomorphic hM.qfOrbitGuards hsub hL
    hLc

end Subsupports

end Cslib.Automata.Register
