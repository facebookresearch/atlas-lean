/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Complement
public import CSLibExt.Computability.Languages.Congruences.Nerode

import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Orbit-finite Myhill–Nerode theorem for register automata

This module formalizes Theorem 3 of Klin, Lasota, and Toruńczyk (FoSSaCS 2021) — the orbit-finite
Myhill–Nerode characterization of deterministically recognizable data languages originally proved
by Bojańczyk, Klin, and Lasota (LMCS 2014, Theorems 3.8 and 6.4).

## Main definitions

* `Cslib.Automata.Register.DataNerodeClass`: the Nerode equivalence classes
  (`Cslib.Language.NerodeClass L`) of an equivariant data language, equipped with the induced
  group action.
* `Cslib.Automata.Register.OrbitFiniteDA`: an equivariant Mathlib `DFA` over `S × Atom` whose
  state space is orbit-finite (`Cslib.Nominal.OrbitFinite`).

## Main results

* `orbitFinite_nerodeClass_iff_orbitFiniteDA`: an equivariant data language is recognized by an
  orbit-finite deterministic automaton iff its Nerode quotient is orbit-finite.
* `orbitFinite_nerodeClass_of_dra`: over any oligomorphic structure, every DRA-recognizable
  language has an orbit-finite Nerode quotient.
* `draRecognizable_iff_orbitFinite_nerodeClass`: **Theorem 3** for equality atoms — an
  equivariant data language over `(Atom, =)` is DRA-recognizable iff its Myhill–Nerode quotient is
  orbit-finite.

## References

* B. Klin, S. Lasota, and S. Toruńczyk, *Nondeterministic and co-Nondeterministic Implies
  Deterministic, for Data Languages*, FoSSaCS 2021, Section 5 and Theorem 3.
* M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*, Log. Methods Comput.
  Sci. 10(3), 2014, Theorems 3.8 and 6.4.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Equivariant Nerode classes and orbit-finite deterministic automata -/

section NerodeAction

variable {G S Atom : Type*} [Group G] [MulAction G Atom]

/-- For an equivariant data language `L`, the action `actWord g` respects
`Cslib.Language.nerodeRel`. -/
theorem nerodeRel_actWord {L : Language (S × Atom)} (hL : IsEquivariantLang G L)
    (g : G) {u v : List (S × Atom)} (h : nerodeRel L u v) :
    nerodeRel L (actWord g u) (actWord g v) := by
  rw [nerodeRel_iff] at h ⊢
  intro z
  have heq := isEquivariantLang_iff.mp hL g⁻¹
  have h1 : actWord g u ++ z ∈ L ↔ u ++ actWord g⁻¹ z ∈ L := by
    simpa [actWord_append, actWord_inv_cancel] using (heq (actWord g u ++ z)).symm
  have h2 : actWord g v ++ z ∈ L ↔ v ++ actWord g⁻¹ z ∈ L := by
    simpa [actWord_append, actWord_inv_cancel] using (heq (actWord g v ++ z)).symm
  rw [h1, h2]
  exact h (actWord g⁻¹ z)

/-- The Nerode classes `Cslib.Language.NerodeClass L` of an equivariant data language `L`, wrapped
as a `G`-set via `g • ⟨[u]⟩ = ⟨[actWord g u]⟩`. -/
@[ext]
structure DataNerodeClass {G S Atom : Type*} [Group G] [MulAction G Atom]
    (L : Language (S × Atom)) (hL : IsEquivariantLang G L) where
  /-- The underlying Nerode equivalence class from `CSLibExt`. -/
  toNerode : NerodeClass L

namespace DataNerodeClass

variable {L : Language (S × Atom)} {hL : IsEquivariantLang G L}

/-- Canonical projection from data words to `DataNerodeClass L hL`. -/
def mkClass (u : List (S × Atom)) : DataNerodeClass L hL :=
  ⟨nerodeClass L u⟩

theorem mkClass_eq_iff {u v : List (S × Atom)} :
    (mkClass (hL := hL) u) = mkClass v ↔ nerodeRel L u v := by
  constructor
  · intro h
    exact (nerodeClass_eq_iff (L := L)).mp (congrArg DataNerodeClass.toNerode h)
  · intro h
    exact DataNerodeClass.ext ((nerodeClass_eq_iff (L := L)).mpr h)

instance : MulAction G (DataNerodeClass L hL) where
  smul g q :=
    ⟨Quotient.map (sa := nerodeSetoid L) (sb := nerodeSetoid L) (actWord g)
      (fun _ _ h => nerodeRel_actWord hL g h) q.toNerode⟩
  one_smul q := by
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      apply DataNerodeClass.ext
      change nerodeClass L (actWord (1 : G) u) = nerodeClass L u
      rw [actWord_one]
  mul_smul g₁ g₂ q := by
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      apply DataNerodeClass.ext
      change nerodeClass L (actWord (g₁ * g₂) u) = nerodeClass L (actWord g₁ (actWord g₂ u))
      rw [actWord_mul]

@[simp]
theorem smul_mkClass (g : G) (u : List (S × Atom)) :
    g • (mkClass (hL := hL) u) = mkClass (actWord g u) := rfl

/-- Transition function on `DataNerodeClass L hL`, wrapping `NerodeClass.step`. -/
def step (q : DataNerodeClass L hL) (p : S × Atom) : DataNerodeClass L hL :=
  ⟨q.toNerode.step p⟩

@[simp]
theorem step_mkClass (u : List (S × Atom)) (p : S × Atom) :
    (mkClass (hL := hL) u).step p = mkClass (u ++ [p]) := rfl

theorem step_equivariant (g : G) (q : DataNerodeClass L hL) (p : S × Atom) :
    (g • q).step (actLetter g p) = g • q.step p := by
  rcases q with ⟨q⟩
  induction q using Quotient.inductionOn with
  | _ u =>
    apply DataNerodeClass.ext
    change nerodeClass L (actWord g u ++ [actLetter g p]) = nerodeClass L (actWord g (u ++ [p]))
    rw [actWord_append]
    rfl

/-- Accepting Nerode classes, wrapping `NerodeClass.Accepting`. -/
def Accepting (L : Language (S × Atom)) (hL : IsEquivariantLang G L) :
    Set (DataNerodeClass L hL) :=
  {q | q.toNerode ∈ NerodeClass.Accepting L}

@[simp]
theorem mkClass_mem_accepting (u : List (S × Atom)) :
    mkClass (hL := hL) u ∈ Accepting L hL ↔ u ∈ L := Iff.rfl

theorem accepting_equivariant (g : G) :
    g • Accepting L hL = Accepting L hL := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  rcases q with ⟨q⟩
  induction q using Quotient.inductionOn with
  | _ u =>
    change actWord g⁻¹ u ∈ L ↔ u ∈ L
    exact isEquivariantLang_iff.mp hL g⁻¹ u

/-- Over equality atoms, `DataNerodeClass L hL` is a `PermNominalSet`: each class `[u]` is
supported by the finite set of atoms occurring in `u`. -/
instance instPermNominalSet [DecidableEq Atom] {L : Language (S × Atom)}
    {hL : IsEquivariantLang (Equiv.Perm Atom) L} :
    PermNominalSet Atom (DataNerodeClass L hL) where
  finiteSupport q := by
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      refine ⟨wordAtoms u, fun π hπ => ?_⟩
      change mkClass (hL := hL) (actWord π u) = mkClass u
      rw [actWord_eq_self_of_fix_wordAtoms fun a ha => hπ ha]

/-- For an equivariant language over equality atoms, transitioning by `(s, a)` adds at most `a`
to the least support of a Nerode class. -/
theorem permSupp_step_subset [Infinite Atom] [DecidableEq Atom]
    {L : Language (S × Atom)} {hL : IsEquivariantLang (Equiv.Perm Atom) L}
    (q : DataNerodeClass L hL) (s : S) (a : Atom) :
    permSupp (Atom := Atom) (q.step (s, a)) ⊆ insert a (permSupp (Atom := Atom) q) := by
  apply permSupp_subset
  intro π hπ
  have ha : π a = a := hπ (Finset.mem_coe.mpr (Finset.mem_insert_self a _))
  have hq : π • q = q := permSupp_supports (Atom := Atom) q π fun {b} hb =>
    hπ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
  rw [← step_equivariant, hq]
  simp [actLetter, ha]

end DataNerodeClass

/-- An equivariant deterministic automaton (over `S × Atom`) whose state space is orbit-finite. -/
structure OrbitFiniteDA (G Atom S Q : Type*) [Group G] [MulAction G Atom] [MulAction G Q]
    extends DFA (S × Atom) Q where
  /-- The state space is orbit-finite under `G`. -/
  orbitFinite : OrbitFinite G Atom (Set.univ : Set Q)
  /-- The start state is equivariant. -/
  start_equivariant : ∀ g : G, g • start = start
  /-- The transition function is equivariant. -/
  step_equivariant : ∀ (g : G) (q : Q) (p : S × Atom),
    step (g • q) (actLetter g p) = g • step q p
  /-- The accepting states form an equivariant subset. -/
  accept_equivariant : ∀ g : G, g • accept = accept

theorem OrbitFiniteDA.eval_actWord {Q : Type*} [MulAction G Q]
    (D : OrbitFiniteDA G Atom S Q) (g : G) (w : List (S × Atom)) :
    D.eval (actWord g w) = g • D.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    change D.start = g • D.start
    exact (D.start_equivariant g).symm
  | append_singleton w p ih =>
    simp only [actWord_append, actWord_cons, actWord_nil, DFA.eval, DFA.evalFrom_append_singleton]
    change D.step (D.eval (actWord g w)) (actLetter g p) = g • D.step (D.eval w) p
    rw [ih, D.step_equivariant]

/-- **Orbit-finite Myhill–Nerode (abstract form, [Bojańczyk–Klin–Lasota 2014, Thm. 3.8]):**
an equivariant data language `L` is recognized by an orbit-finite deterministic automaton iff its
Nerode quotient `DataNerodeClass L hL` is orbit-finite. -/
theorem orbitFinite_nerodeClass_iff_orbitFiniteDA.{u, v} {G : Type*} {S : Type u} {Atom : Type v}
    [Group G] [MulAction G Atom] {L : Language (S × Atom)}
    (hL : IsEquivariantLang G L) :
    OrbitFinite G Atom (Set.univ : Set (DataNerodeClass L hL)) ↔
      ∃ (Q : Type max u v) (_ : MulAction G Q) (D : OrbitFiniteDA G Atom S Q), D.accepts = L := by
  classical
  constructor
  · intro hOF
    let D : OrbitFiniteDA G Atom S (DataNerodeClass L hL) :=
      { step := DataNerodeClass.step
        start := DataNerodeClass.mkClass []
        accept := DataNerodeClass.Accepting L hL
        orbitFinite := hOF
        start_equivariant := fun _ => rfl
        step_equivariant := DataNerodeClass.step_equivariant
        accept_equivariant := DataNerodeClass.accepting_equivariant }
    have hEval : ∀ u v, D.evalFrom (DataNerodeClass.mkClass u) v =
        DataNerodeClass.mkClass (u ++ v) := by
      intro u v
      induction v using List.reverseRecOn with
      | nil => simp [DFA.evalFrom]
      | append_singleton v p ih =>
        simp only [DFA.evalFrom_append_singleton, ih]
        rw [← List.append_assoc]
        rfl
    refine ⟨DataNerodeClass L hL, inferInstance, D, ?_⟩
    ext w
    rw [DFA.mem_accepts]
    have h1 : D.eval w = DataNerodeClass.mkClass w := by
      simpa [DFA.eval] using hEval [] w
    rw [h1]
    exact DataNerodeClass.mkClass_mem_accepting w
  · rintro ⟨Q, _, D, rfl⟩
    have hDorb : ∃ l, HasAtMostOrbits G (Set.univ : Set Q) l :=
      (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mp D.orbitFinite
    obtain ⟨l, hQorb⟩ := hDorb
    have hreach_orb : HasAtMostOrbits G (Set.range D.eval) l := hQorb.subset (Set.subset_univ _)
    let proj : Q → DataNerodeClass D.accepts hL := fun q =>
      if h : ∃ u : List (S × Atom), D.eval u = q then
        DataNerodeClass.mkClass (Classical.choose h)
      else DataNerodeClass.mkClass []
    have hproj_eval : ∀ u : List (S × Atom), proj (D.eval u) = DataNerodeClass.mkClass u := by
      intro u
      have hex : ∃ v, D.eval v = D.eval u := ⟨u, rfl⟩
      simp only [proj, hex, ↓reduceDIte]
      apply DataNerodeClass.mkClass_eq_iff.mpr
      rw [nerodeRel_iff]
      intro z
      have hspec : D.eval (Classical.choose hex) = D.eval u := Classical.choose_spec hex
      change D.eval (Classical.choose hex ++ z) ∈ D.accept ↔ D.eval (u ++ z) ∈ D.accept
      simp only [DFA.eval, DFA.evalFrom_of_append]
      change D.evalFrom (D.eval (Classical.choose hex)) z ∈ D.accept ↔
        D.evalFrom (D.eval u) z ∈ D.accept
      rw [hspec]
    have hproj_eqv : ∀ g : G, ∀ q ∈ Set.range D.eval, proj (g • q) = g • proj q := by
      rintro g _ ⟨u, rfl⟩
      rw [← D.eval_actWord g u, hproj_eval (actWord g u), hproj_eval u,
        DataNerodeClass.smul_mkClass]
    obtain ⟨reps, hcard, hsub, hcov⟩ := hreach_orb
    refine (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
      ⟨l, reps.image proj, Finset.card_image_le.trans hcard, Set.subset_univ _, ?_⟩
    intro q _
    rcases q with ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨r, hr, g, hgr⟩ := hcov (D.eval u) ⟨u, rfl⟩
      dsimp only at hgr
      refine ⟨proj r, Finset.mem_image_of_mem proj hr, g, ?_⟩
      dsimp only
      rw [← hproj_eqv g r (hsub hr), hgr, hproj_eval u]
      rfl

end NerodeAction

/-! ### Theorem 3: Orbit-finite Myhill–Nerode for DRA -/

/-- Over any oligomorphic structure `M`, every DRA-recognizable language has an orbit-finite
Myhill–Nerode quotient. -/
theorem orbitFinite_nerodeClass_of_dra {Sig : ℕ → Type*} {Atom S : Type*}
    {M : RelStructure Sig Atom} (holigo : Oligomorphic M)
    {L : Language (S × Atom)} (hDRA : IsDRARecognizable M L) :
    ∃ hL : IsEquivariantLang (RelAut M) L,
      OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hL)) := by
  classical
  obtain ⟨r, -, Q, hQ, A, hdet, rfl⟩ := hDRA
  let _ := Fintype.ofFinite Q
  have hL : IsEquivariantLang (RelAut M) A.language := A.language_equivariant
  refine ⟨hL, ?_⟩
  -- Every `Fin r → Option Atom` has finitely many `RelAut M`-orbits by oligomorphicity.
  have hfinOpt : Finite (MulAction.orbitRel.Quotient (RelAut M) (Fin r → Option Atom)) := by
    have hmaskFin : ∀ mask : Finset (Fin r),
        Finite (MulAction.orbitRel.Quotient (RelAut M) (↥mask → Atom)) := by
      intro mask
      obtain ⟨e⟩ := (⟨Fintype.equivOfCardEq (by simp : Fintype.card (Fin mask.card) =
        Fintype.card ↥mask)⟩ : Nonempty (Fin mask.card ≃ ↥mask))
      have _ := holigo mask.card
      let mapFun : (Fin mask.card → Atom) → (↥mask → Atom) := fun v i => v (e.symm i)
      refine Finite.of_surjective
        (f := Quotient.map (sa := MulAction.orbitRel (RelAut M) (Fin mask.card → Atom))
          (sb := MulAction.orbitRel (RelAut M) (↥mask → Atom)) mapFun
          (by
            rintro v₁ v₂ ⟨π, hπ⟩
            refine ⟨π, funext fun i => ?_⟩
            exact congrFun hπ (e.symm i))) ?_
      intro q
      induction q using Quotient.inductionOn with
      | _ f =>
        refine ⟨⟦fun j => f (e j)⟧, Quotient.sound ⟨1, funext fun i => ?_⟩⟩
        simp [mapFun]
    let toOpt : (Σ mask : Finset (Fin r),
        MulAction.orbitRel.Quotient (RelAut M) (↥mask → Atom)) →
        MulAction.orbitRel.Quotient (RelAut M) (Fin r → Option Atom) := fun ⟨mask, qf⟩ =>
      Quotient.lift (s := MulAction.orbitRel (RelAut M) (↥mask → Atom))
        (fun f => ⟦fun i => if hi : i ∈ mask then some (f ⟨i, hi⟩) else none⟧)
        (by
          rintro f₁ f₂ ⟨π, hπ⟩
          apply Quotient.sound
          refine ⟨π, funext fun i => ?_⟩
          by_cases hi : i ∈ mask
          · simp only [Pi.smul_apply, hi, ↓reduceDIte, Option.smul_some]
            exact congrArg some (congrFun hπ ⟨i, hi⟩)
          · simp [Pi.smul_apply, hi]) qf
    refine Finite.of_surjective toOpt ?_
    intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      refine ⟨⟨definedRegs a, ⟦fun i : ↥(definedRegs a) =>
        (a i.1).get (Finset.mem_filter.mp i.2).2⟧⟩, ?_⟩
      apply Quotient.sound
      refine ⟨1, funext fun i => ?_⟩
      simp only [one_smul]
      by_cases hi : i ∈ definedRegs a
      · simp only [hi, ↓reduceDIte, Option.some_get]
      · simp only [hi, ↓reduceDIte]
        exact Option.not_isSome_iff_eq_none.mp fun h =>
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  have hfinConf : Finite (MulAction.orbitRel.Quotient (RelAut M) (Option (Config Q Atom r))) := by
    let f : Option (Q × MulAction.orbitRel.Quotient (RelAut M) (Fin r → Option Atom)) →
        MulAction.orbitRel.Quotient (RelAut M) (Option (Config Q Atom r)) := fun
      | none => ⟦none⟧
      | some (q, oa) => Quotient.lift (s := MulAction.orbitRel (RelAut M) (Fin r → Option Atom))
          (fun a => ⟦some ⟨q, a⟩⟧)
          (by
            rintro a b ⟨π, hπ⟩
            exact Quotient.sound ⟨π, congrArg some (Config.ext rfl hπ)⟩) oa
    refine Finite.of_surjective f ?_
    intro x
    induction x using Quotient.inductionOn with
    | _ oc =>
      cases oc with
      | none => exact ⟨none, rfl⟩
      | some c => exact ⟨some (c.state, ⟦c.regs⟧), rfl⟩
  let runOpt : List (S × Atom) → Option (Config Q Atom r) := fun u =>
    if h : (A.reachable u).Nonempty then some (Classical.choose h) else none
  have hrunOpt_eqv : ∀ (π : RelAut M) (u : List (S × Atom)),
      runOpt (actWord π u) = π • runOpt u := by
    intro π u
    by_cases hu : (A.reachable u).Nonempty
    · have hπu : (A.reachable (actWord π u)).Nonempty := by
        rw [A.reachable_actWord π u]
        obtain ⟨c, hc⟩ := hu
        exact ⟨π • c, Set.smul_mem_smul_set hc⟩
      simp only [runOpt, hu, hπu, ↓reduceDIte, Option.smul_some]
      apply congrArg some
      have hc1 : Classical.choose hπu ∈ A.reachable (actWord π u) := Classical.choose_spec hπu
      have hc2 : π • Classical.choose hu ∈ A.reachable (actWord π u) := by
        rw [A.reachable_actWord π u]
        exact Set.smul_mem_smul_set (Classical.choose_spec hu)
      exact RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet (actWord π u) hc1 hc2
    · have hπu : ¬(A.reachable (actWord π u)).Nonempty := by
        rw [A.reachable_actWord π u]
        rintro ⟨c, hc⟩
        obtain ⟨c₀, hc₀, -⟩ := hc
        exact hu ⟨c₀, hc₀⟩
      simp only [runOpt, hu, hπu, ↓reduceDIte, Option.smul_none]
  have hnerode_of_runOpt :
      ∀ {u v : List (S × Atom)}, runOpt u = runOpt v → nerodeRel A.language u v := by
    intro u v hEq
    rw [nerodeRel_iff]
    intro z
    by_cases hu : (A.reachable u).Nonempty
    · have hv : (A.reachable v).Nonempty := by
        by_contra hnv
        simp only [runOpt, hu, hnv, ↓reduceDIte] at hEq
        cases hEq
      simp only [runOpt, hu, hv, ↓reduceDIte, Option.some.injEq] at hEq
      have hcu : Classical.choose hu ∈ A.reachable u := Classical.choose_spec hu
      have hcv : Classical.choose hv ∈ A.reachable v := Classical.choose_spec hv
      have hmem : ∀ (w : List (S × Atom)) (c : Config Q Atom r), c ∈ A.reachable w →
          (w ++ z ∈ A.language ↔ z ∈ A.configLang c) := by
        intro w c hcw
        have hq := congrArg (z ∈ ·) (A.leftQuotient_language w)
        change (w ++ z ∈ A.language) =
          (z ∈ ⋃ c' ∈ A.reachable w, (A.configLang c' : Set (List (S × Atom)))) at hq
        rw [hq]
        constructor
        · intro hz
          obtain ⟨c', hc', hz'⟩ := Set.mem_iUnion₂.mp hz
          have hceq : c' = c :=
            RegisterAutomaton.reachable_subsingleton_of_isDeterministic hdet w hc' hcw
          exact hceq ▸ hz'
        · intro hz
          exact Set.mem_iUnion₂.mpr ⟨c, hcw, hz⟩
      rw [hmem u _ hcu, hmem v _ hcv, hEq]
    · have hv : ¬(A.reachable v).Nonempty := by
        intro hv
        simp only [runOpt, hu, hv, ↓reduceDIte] at hEq
        cases hEq
      have hnot : ∀ w : List (S × Atom), ¬(A.reachable w).Nonempty → w ++ z ∉ A.language := by
        rintro w hnw ⟨c', ⟨q₀, hq₀, hr⟩, -⟩
        obtain ⟨c, h1, -⟩ := RegisterAutomaton.run_append_iff.mp hr
        exact hnw ⟨c, q₀, hq₀, h1⟩
      exact iff_of_false (hnot u hu) (hnot v hv)
  let toOrb : Option (Config Q Atom r) →
      MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass A.language hL) := fun oc =>
    if h : ∃ u, runOpt u = oc then ⟦DataNerodeClass.mkClass (Classical.choose h)⟧
    else ⟦DataNerodeClass.mkClass []⟧
  have htoOrb_inv : ∀ (π : RelAut M) (oc : Option (Config Q Atom r)),
      toOrb (π • oc) = toOrb oc := by
    intro π oc
    by_cases h : ∃ u, runOpt u = oc
    · have hπ : ∃ u, runOpt u = π • oc := by
        obtain ⟨u, rfl⟩ := h
        exact ⟨actWord π u, hrunOpt_eqv π u⟩
      simp only [toOrb, h, hπ, ↓reduceDIte]
      apply Quotient.sound
      refine ⟨π, ?_⟩
      dsimp only
      rw [DataNerodeClass.smul_mkClass]
      apply DataNerodeClass.mkClass_eq_iff.mpr
      apply hnerode_of_runOpt
      rw [hrunOpt_eqv, Classical.choose_spec h, Classical.choose_spec hπ]
    · have hπ : ¬∃ u, runOpt u = π • oc := by
        rintro ⟨u, hu⟩
        exact h ⟨actWord π⁻¹ u, by rw [hrunOpt_eqv, hu, inv_smul_smul]⟩
      simp only [toOrb, h, hπ, ↓reduceDIte]
  have hfinNerode :
      Finite (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass A.language hL)) := by
    refine Finite.of_surjective
      (f := Quotient.lift (s := MulAction.orbitRel (RelAut M) (Option (Config Q Atom r))) toOrb
        (by rintro oc₁ oc₂ ⟨π, hπ⟩; dsimp only at hπ; rw [← hπ]; exact htoOrb_inv π oc₂)) ?_
    intro q
    induction q using Quotient.inductionOn with
    | _ c =>
      rcases c with ⟨c⟩
      induction c using Quotient.inductionOn with
      | _ u =>
        refine ⟨⟦runOpt u⟧, ?_⟩
        have hex : ∃ v, runOpt v = runOpt u := ⟨u, rfl⟩
        change toOrb (runOpt u) = ⟦DataNerodeClass.mkClass u⟧
        simp only [toOrb, hex, ↓reduceDIte]
        apply Quotient.sound
        refine ⟨1, ?_⟩
        dsimp only
        rw [one_smul]
        exact DataNerodeClass.mkClass_eq_iff.mpr
          (hnerode_of_runOpt (Classical.choose_spec hex).symm)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass A.language hL))
  refine (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
    ⟨Fintype.card (MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass A.language hL)),
      Finset.univ.image Quotient.out, Finset.card_image_le, Set.subset_univ _, ?_⟩
  intro x _
  refine ⟨Quotient.out (⟦x⟧ : MulAction.orbitRel.Quotient (RelAut M)
      (DataNerodeClass A.language hL)),
    Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  have hq : (⟦Quotient.out (⟦x⟧ : MulAction.orbitRel.Quotient (RelAut M)
      (DataNerodeClass A.language hL))⟧ :
      MulAction.orbitRel.Quotient (RelAut M) (DataNerodeClass A.language hL)) = ⟦x⟧ :=
    Quotient.out_eq _
  obtain ⟨π, hπ⟩ := Quotient.exact hq
  exact ⟨π⁻¹, by dsimp only at hπ ⊢; rw [← hπ, inv_smul_smul]⟩

/-- The equality-atom Nerode construction with a prescribed positive register budget `r > 0`: if
the Nerode quotient of an equivariant language has at most `l` orbits in total and every Nerode
class has least support of size at most `r`, there is a deterministic recognizer with `r` registers
and at most `l * r ^ r` control states. -/
theorem exists_dra_of_nerode_bounds {Atom S : Type*} [Infinite Atom] [DecidableEq Atom]
    [Finite S] {L : Language (S × Atom)} (hL : IsEquivariantLang (Equiv.Perm Atom) L)
    {l r : ℕ} (hr_pos : 0 < r)
    (horb : HasAtMostOrbits (Equiv.Perm Atom) (Set.univ : Set (DataNerodeClass L hL)) l)
    (hdim : ∀ q : DataNerodeClass L hL, (permSupp (Atom := Atom) q).card ≤ r) :
    ∃ n ≤ l * r ^ r, ∃ D : RegisterAutomaton (eqStructure Atom) S (Fin n) r,
      D.IsDeterministic ∧ D.language = L := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨reps, hcard, -, hcov⟩ := horb
  let d : ↥reps → ℕ := fun o => (permSupp (Atom := Atom) o.1).card
  have hd_le : ∀ o : ↥reps, d o ≤ r := fun o => hdim o.1
  have henum : ∀ o : ↥reps, Nonempty (Fin (d o) ≃ ↥(permSupp (Atom := Atom) o.1)) := fun o =>
    ⟨Fintype.equivOfCardEq (by simp [d])⟩
  let enum : ∀ o : ↥reps, Fin (d o) ≃ ↥(permSupp (Atom := Atom) o.1) := fun o =>
    Classical.choice (henum o)
  have hfresh : ∀ o : ↥reps, ∃ a : Atom, a ∉ permSupp (Atom := Atom) o.1 := fun o => by
    obtain ⟨a, -, ha⟩ := (Set.infinite_univ (α := Atom)).exists_notMem_finset
      (permSupp (Atom := Atom) o.1)
    exact ⟨a, ha⟩
  let freshAtom : ↥reps → Atom := fun o => Classical.choose (hfresh o)
  have hfreshAtom : ∀ o : ↥reps, freshAtom o ∉ permSupp (Atom := Atom) o.1 := fun o =>
    Classical.choose_spec (hfresh o)
  let Q : Type _ := Σ o : ↥reps, (Fin (d o) ↪ Fin r)
  have _ : Finite Q := inferInstance
  have hinit_cov := hcov (DataNerodeClass.mkClass (hL := hL) []) (Set.mem_univ _)
  let o₀ : ↥reps := ⟨Classical.choose hinit_cov, (Classical.choose_spec hinit_cov).1⟩
  have ho₀_orb : DataNerodeClass.mkClass (hL := hL) [] ∈
      MulAction.orbit (Equiv.Perm Atom) o₀.1 := (Classical.choose_spec hinit_cov).2
  have ho₀_supp : permSupp (Atom := Atom) o₀.1 = ∅ := by
    obtain ⟨π, hπ⟩ := ho₀_orb
    have hnil_eqv : ∀ σ : Equiv.Perm Atom, σ • DataNerodeClass.mkClass (hL := hL) [] =
        DataNerodeClass.mkClass [] := fun _ => rfl
    have hnil_supp : permSupp (Atom := Atom) (DataNerodeClass.mkClass (hL := hL) []) = ∅ :=
      (permSupp_eq_empty_iff _).mpr hnil_eqv
    have h1 : permSupp (Atom := Atom) (π • o₀.1) = ∅ := by simpa [hπ] using hnil_supp
    rw [permSupp_smul] at h1
    exact Finset.image_eq_empty.mp h1
  have hd₀ : d o₀ = 0 := by simp [d, ho₀_supp]
  let ρ₀ : Fin (d o₀) ↪ Fin r :=
    ⟨fun i => Fin.elim0 (hd₀ ▸ i), fun i => Fin.elim0 (hd₀ ▸ i)⟩
  let q₀ : Q := ⟨o₀, ρ₀⟩
  let hitGuard {o : ↥reps} (ρ : Fin (d o) ↪ Fin r) (j : Fin (d o)) : QFFormula eqSig r :=
    .and (.eq none (some (ρ j)))
      (QFFormula.bigAnd (List.ofFn fun i : Fin j.1 =>
        .neg (.eq none (some (ρ ⟨i.1, Nat.lt_trans i.2 j.2⟩)))))
  let freshGuard {o : ↥reps} (ρ : Fin (d o) ↪ Fin r) : QFFormula eqSig r :=
    QFFormula.bigAnd (List.ofFn fun i : Fin (d o) => .neg (.eq none (some (ρ i))))
  let orbOf (y : DataNerodeClass L hL) : ↥reps :=
    ⟨Classical.choose (hcov y (Set.mem_univ _)),
      (Classical.choose_spec (hcov y (Set.mem_univ _))).1⟩
  let permOf (y : DataNerodeClass L hL) : Equiv.Perm Atom :=
    Classical.choose (Classical.choose_spec (hcov y (Set.mem_univ _))).2
  have hpermOf : ∀ y, permOf y • (orbOf y).1 = y := fun y =>
    Classical.choose_spec (Classical.choose_spec (hcov y (Set.mem_univ _))).2
  have hsupp_permOf : ∀ y, permSupp (Atom := Atom) y =
      (permSupp (Atom := Atom) (orbOf y).1).image (permOf y) := fun y => by
    rw [← permSupp_smul, hpermOf y]
  let embedOfSubset {o : ↥reps} {y : DataNerodeClass L hL}
      (hsub : permSupp (Atom := Atom) y ⊆ permSupp (Atom := Atom) o.1) :
      Fin (d (orbOf y)) ↪ Fin (d o) :=
    ⟨fun k =>
      have hk : permOf y (enum (orbOf y) k).1 ∈ permSupp (Atom := Atom) o.1 := by
        apply hsub
        rw [hsupp_permOf y]
        exact Finset.mem_image_of_mem _ (enum (orbOf y) k).2
      (enum o).symm ⟨permOf y (enum (orbOf y) k).1, hk⟩,
     by
      intro k₁ k₂ hEq
      have h1 := congrArg (fun idx => (enum o idx).1) hEq
      simp only [Equiv.apply_symm_apply] at h1
      exact (enum (orbOf y)).injective (Subtype.ext ((permOf y).injective h1))⟩
  let mkHitRule (q : Q) (s : S) (j : Fin (d q.1)) : TransitionRule Q S eqSig r :=
    let y := q.1.1.step (s, (enum q.1 j).1)
    have hsub : permSupp (Atom := Atom) y ⊆ permSupp (Atom := Atom) q.1.1 := by
      refine (DataNerodeClass.permSupp_step_subset q.1.1 s (enum q.1 j).1).trans ?_
      exact Finset.insert_subset_iff.mpr ⟨(enum q.1 j).2, Finset.Subset.refl _⟩
    ⟨q, s, hitGuard q.2 j, none, ⟨orbOf y, (embedOfSubset hsub).trans q.2⟩⟩
  -- For each `(q, s)`, construct the fresh transition's `(store, dst)` together with its
  -- register-preservation contract in one shot, avoiding duplicate `Classical.choose` terms.
  have hfreshData : ∀ (q : Q) (s : S),
      ∃ (st : Option (Fin r)) (ρ' : Fin (d (orbOf (q.1.1.step (s, freshAtom q.1)))) ↪ Fin r),
        let y := q.1.1.step (s, freshAtom q.1)
        let o' := orbOf y
        let τ := permOf y
        ∀ (regs : Fin r → Option Atom) (π πt : Equiv.Perm Atom) (a : Atom),
          (∀ j : Fin (d q.1), regs (q.2 j) = some (π (enum q.1 j).1)) →
          (∀ z ∈ permSupp (Atom := Atom) q.1.1, πt z = π z) →
          πt (freshAtom q.1) = a →
          ∀ k : Fin (d o'),
            Config.update regs st a (ρ' k) = some ((πt * τ) (enum o' k).1) := by
    intro q s
    let aStar := freshAtom q.1
    let y := q.1.1.step (s, aStar)
    let o' := orbOf y
    let τ := permOf y
    by_cases ha : aStar ∈ permSupp (Atom := Atom) y
    · have hexK : ∃ k : Fin (d o'), τ (enum o' k).1 = aStar := by
        rw [hsupp_permOf y] at ha
        obtain ⟨b, hb, hτb⟩ := Finset.mem_image.mp ha
        exact ⟨(enum o').symm ⟨b, hb⟩, by simpa using hτb⟩
      let kStar : Fin (d o') := Classical.choose hexK
      have hkStar : τ (enum o' kStar).1 = aStar := Classical.choose_spec hexK
      have hother : ∀ k : Fin (d o'), k ≠ kStar →
          τ (enum o' k).1 ∈ permSupp (Atom := Atom) q.1.1 := by
        intro k hk
        have hmem : τ (enum o' k).1 ∈ permSupp (Atom := Atom) y := by
          rw [hsupp_permOf y]
          exact Finset.mem_image_of_mem _ (enum o' k).2
        rcases Finset.mem_insert.mp
          (DataNerodeClass.permSupp_step_subset q.1.1 s aStar hmem) with hEq | hIn
        · exfalso
          exact hk ((enum o').injective (Subtype.ext (τ.injective (hEq.trans hkStar.symm))))
        · exact hIn
      let kept : Finset (Fin r) :=
        (Finset.univ.erase kStar).attach.image fun k =>
          q.2 ((enum q.1).symm ⟨τ (enum o' k.1).1, hother k.1 (Finset.mem_erase.mp k.2).1⟩)
      have hkept_lt : kept.card < (Finset.univ : Finset (Fin r)).card := by
        have hdo' : d o' ≤ r := hd_le o'
        have hkpos : 0 < d o' := Fin.pos kStar
        calc kept.card ≤ (Finset.univ.erase kStar).attach.card := Finset.card_image_le
          _ = (Finset.univ.erase kStar).card := Finset.card_attach
          _ = d o' - 1 := by simp [Finset.card_erase_of_mem]
          _ < d o' := Nat.sub_lt hkpos Nat.zero_lt_one
          _ ≤ r := hdo'
          _ = (Finset.univ : Finset (Fin r)).card := by simp
      have hexFree : ∃ i : Fin r, i ∉ kept := by
        by_contra hAll
        push Not at hAll
        exact not_lt_of_ge (Finset.card_le_card fun i _ => hAll i) hkept_lt
      let iStar : Fin r := Classical.choose hexFree
      have hiStar : iStar ∉ kept := Classical.choose_spec hexFree
      let ρ' : Fin (d o') ↪ Fin r :=
        ⟨fun k => if hk : k = kStar then iStar
          else q.2 ((enum q.1).symm ⟨τ (enum o' k).1, hother k hk⟩),
         by
          intro k₁ k₂ hEq
          by_cases h₁ : k₁ = kStar <;> by_cases h₂ : k₂ = kStar
          · exact h₁.trans h₂.symm
          · exfalso
            simp only [h₁, h₂, ↓reduceDIte] at hEq
            apply hiStar
            rw [hEq]
            exact Finset.mem_image.mpr
              ⟨⟨k₂, Finset.mem_erase.mpr ⟨h₂, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩
          · exfalso
            simp only [h₁, h₂, ↓reduceDIte] at hEq
            apply hiStar
            rw [← hEq]
            exact Finset.mem_image.mpr
              ⟨⟨k₁, Finset.mem_erase.mpr ⟨h₁, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩
          · simp only [h₁, h₂, ↓reduceDIte] at hEq
            have hidx := q.2.injective hEq
            have hval := congrArg (fun idx => (enum q.1 idx).1) hidx
            simp only [Equiv.apply_symm_apply] at hval
            exact (enum o').injective (Subtype.ext (τ.injective hval))⟩
      refine ⟨some iStar, ρ', fun regs π πt a hregs hagree haStar k => ?_⟩
      by_cases hk : k = kStar
      · subst hk
        have hρk : ρ' kStar = iStar := by
          change (if hk : kStar = kStar then iStar else _) = iStar
          simp
        rw [hρk, Config.update, Function.update_self]
        congr 1
        change a = πt (τ (enum o' kStar).1)
        rw [hkStar, haStar]
      · have hρk : ρ' k = q.2 ((enum q.1).symm ⟨τ (enum o' k).1, hother k hk⟩) := by
          change (if hk' : k = kStar then iStar
            else q.2 ((enum q.1).symm ⟨τ (enum o' k).1, hother k hk'⟩)) = _
          simp [hk]
        rw [hρk, Config.update]
        have hne : q.2 ((enum q.1).symm ⟨τ (enum o' k).1, hother k hk⟩) ≠ iStar := by
          intro hEq
          apply hiStar
          rw [← hEq]
          exact Finset.mem_image.mpr
            ⟨⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩⟩, Finset.mem_attach _ _, rfl⟩
        rw [Function.update_of_ne hne, hregs]
        congr 1
        simp only [Equiv.apply_symm_apply]
        change π (τ (enum o' k).1) = πt (τ (enum o' k).1)
        exact (hagree _ (hother k hk)).symm
    · have hsub : permSupp (Atom := Atom) y ⊆ permSupp (Atom := Atom) q.1.1 := by
        intro a hmem
        rcases Finset.mem_insert.mp (DataNerodeClass.permSupp_step_subset q.1.1 s aStar hmem) with
          rfl | hIn
        · exact absurd hmem ha
        · exact hIn
      refine ⟨none, (embedOfSubset hsub).trans q.2, fun regs π πt a hregs hagree _ k => ?_⟩
      have hmem : τ (enum o' k).1 ∈ permSupp (Atom := Atom) q.1.1 := by
        apply hsub
        rw [hsupp_permOf y]
        exact Finset.mem_image_of_mem _ (enum o' k).2
      change regs (q.2 ((enum q.1).symm ⟨τ (enum o' k).1, hmem⟩)) = some ((πt * τ) (enum o' k).1)
      rw [hregs]
      congr 1
      simp only [Equiv.apply_symm_apply]
      change π (τ (enum o' k).1) = πt (τ (enum o' k).1)
      exact (hagree _ hmem).symm
  let freshStore (q : Q) (s : S) : Option (Fin r) := Classical.choose (hfreshData q s)
  let freshEmb (q : Q) (s : S) : Fin (d (orbOf (q.1.1.step (s, freshAtom q.1)))) ↪ Fin r :=
    Classical.choose (Classical.choose_spec (hfreshData q s))
  have hfreshSpec := fun (q : Q) (s : S) =>
    Classical.choose_spec (Classical.choose_spec (hfreshData q s))
  let mkFreshRule (q : Q) (s : S) : TransitionRule Q S eqSig r :=
    ⟨q, s, freshGuard q.2, freshStore q s, ⟨orbOf (q.1.1.step (s, freshAtom q.1)), freshEmb q s⟩⟩
  let rulesSet : Set (TransitionRule Q S eqSig r) :=
    (Set.range fun p : (Σ q : Q, Fin (d q.1)) × S => mkHitRule p.1.1 p.2 p.1.2) ∪
    (Set.range fun p : Q × S => mkFreshRule p.1 p.2)
  have _ : Finite (Σ q : Q, Fin (d q.1)) := inferInstance
  let A : RegisterAutomaton (eqStructure Atom) S Q r :=
    { init := {q₀}
      accept := {q | q.1.1 ∈ DataNerodeClass.Accepting L hL}
      rules := rulesSet
      rules_finite := (Set.finite_range _).union (Set.finite_range _) }
  have hAdet : A.IsDeterministic := by
    refine ⟨⟨q₀, rfl, fun _ h => h⟩, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hsrc hlab hsat
    rcases ht₁ with ⟨⟨⟨q₁, j₁⟩, s₁⟩, rfl⟩ | ⟨⟨q₁, s₁⟩, rfl⟩
    · rcases ht₂ with ⟨⟨⟨q₂, j₂⟩, s₂⟩, rfl⟩ | ⟨⟨q₂, s₂⟩, rfl⟩
      · have hq : q₁ = q₂ := hsrc
        have hs : s₁ = s₂ := hlab
        subst hq; subst hs
        have hj : j₁ = j₂ := by
          by_contra hne
          obtain ⟨reg, x, h1, h2⟩ := hsat
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h_eq : x = reg (q₁.2 j₁) := h1.1
            have h_ne : x ≠ reg (q₁.2 j₁) := by
              have hmem : (QFFormula.neg (.eq none (some (q₁.2 j₁))) : QFFormula eqSig r) ∈
                  List.ofFn fun i : Fin j₂.1 =>
                    (QFFormula.neg (.eq none (some (q₁.2 ⟨i.1, Nat.lt_trans i.2 j₂.2⟩))) :
                      QFFormula eqSig r) := by
                rw [List.mem_ofFn]
                exact ⟨⟨j₁.1, hlt⟩, rfl⟩
              exact (QFFormula.evalTotal_bigAnd _ _ _ _).mp h2.2 _ hmem
            exact h_ne h_eq
          · have h_eq : x = reg (q₁.2 j₂) := h2.1
            have h_ne : x ≠ reg (q₁.2 j₂) := by
              have hmem : (QFFormula.neg (.eq none (some (q₁.2 j₂))) : QFFormula eqSig r) ∈
                  List.ofFn fun i : Fin j₁.1 =>
                    (QFFormula.neg (.eq none (some (q₁.2 ⟨i.1, Nat.lt_trans i.2 j₁.2⟩))) :
                      QFFormula eqSig r) := by
                rw [List.mem_ofFn]
                exact ⟨⟨j₂.1, hgt⟩, rfl⟩
              exact (QFFormula.evalTotal_bigAnd _ _ _ _).mp h1.2 _ hmem
            exact h_ne h_eq
        subst hj
        exact ⟨rfl, rfl⟩
      · exfalso
        have hq : q₁ = q₂ := hsrc
        subst hq
        obtain ⟨reg, x, h1, h2⟩ := hsat
        have h_eq : x = reg (q₁.2 j₁) := h1.1
        have h_ne : x ≠ reg (q₁.2 j₁) := by
          have hmem : (QFFormula.neg (.eq none (some (q₁.2 j₁))) : QFFormula eqSig r) ∈
              List.ofFn fun i : Fin (d q₁.1) =>
                (QFFormula.neg (.eq none (some (q₁.2 i))) : QFFormula eqSig r) := by
            rw [List.mem_ofFn]
            exact ⟨j₁, rfl⟩
          exact (QFFormula.evalTotal_bigAnd _ _ _ _).mp h2 _ hmem
        exact h_ne h_eq
    · rcases ht₂ with ⟨⟨⟨q₂, j₂⟩, s₂⟩, rfl⟩ | ⟨⟨q₂, s₂⟩, rfl⟩
      · exfalso
        have hq : q₁ = q₂ := hsrc
        subst hq
        obtain ⟨reg, x, h1, h2⟩ := hsat
        have h_eq : x = reg (q₁.2 j₂) := h2.1
        have h_ne : x ≠ reg (q₁.2 j₂) := by
          have hmem : (QFFormula.neg (.eq none (some (q₁.2 j₂))) : QFFormula eqSig r) ∈
              List.ofFn fun i : Fin (d q₁.1) =>
                (QFFormula.neg (.eq none (some (q₁.2 i))) : QFFormula eqSig r) := by
            rw [List.mem_ofFn]
            exact ⟨j₂, rfl⟩
          exact (QFFormula.evalTotal_bigAnd _ _ _ _).mp h1 _ hmem
        exact h_ne h_eq
      · have hq : q₁ = q₂ := hsrc
        have hs : s₁ = s₂ := hlab
        subst hq; subst hs
        exact ⟨rfl, rfl⟩
  have hinv : ∀ w : List (S × Atom),
      ∃ c ∈ A.reachable w, ∃ π : Equiv.Perm Atom,
        π • c.state.1.1 = DataNerodeClass.mkClass (hL := hL) w ∧
        ∀ j : Fin (d c.state.1), c.regs (c.state.2 j) = some (π (enum c.state.1 j).1) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      obtain ⟨π, hπ⟩ := ho₀_orb
      refine ⟨Config.init q₀, ⟨q₀, rfl, .nil _⟩, π, hπ, fun j => Fin.elim0 (hd₀ ▸ j)⟩
    | append_singleton w p ih =>
      obtain ⟨c, ⟨q₁, hq₁, hrun⟩, π, hπq, hregs⟩ := ih
      rcases p with ⟨s, a⟩
      by_cases hhit : ∃ j : Fin (d c.state.1), a = π (enum c.state.1 j).1
      · obtain ⟨j, hj⟩ := hhit
        let y := c.state.1.1.step (s, (enum c.state.1 j).1)
        let t := mkHitRule c.state s j
        have ht : t ∈ A.rules := Or.inl ⟨(⟨c.state, j⟩, s), rfl⟩
        have hguard : QFFormula.evalPartial (eqStructure Atom) c.regs a t.guard := by
          refine ⟨?_, ?_, ?_⟩
          · intro idx hidx
            simp only [t, mkHitRule, hitGuard, QFFormula.usedRegs, Finset.mem_union,
              Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
              Finset.mem_singleton] at hidx
            rcases hidx with rfl | hrest
            · rw [hregs j]; rfl
            · have hsub : (QFFormula.bigAnd (List.ofFn fun i : Fin j.1 =>
                  (QFFormula.neg (.eq none (some (c.state.2 ⟨i.1, Nat.lt_trans i.2 j.2⟩))) :
                    QFFormula eqSig r))).usedRegs ⊆
                  Finset.univ.image c.state.2 := by
                apply QFFormula.usedRegs_bigAnd_subset
                intro φ hφ
                rw [List.mem_ofFn] at hφ
                obtain ⟨i, rfl⟩ := hφ
                intro idx' hidx'
                simp only [QFFormula.usedRegs, Option.toFinset_none, Option.toFinset_some,
                  Finset.empty_union, Finset.mem_singleton] at hidx'
                exact hidx' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
              obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (hsub hrest)
              rw [hregs k]; rfl
          · change a = (c.regs (c.state.2 j)).getD a
            rw [hregs j, Option.getD_some, hj]
          · rw [QFFormula.evalTotal_bigAnd]
            intro φ hφ
            rw [List.mem_ofFn] at hφ
            obtain ⟨i, rfl⟩ := hφ
            change a ≠ (c.regs (c.state.2 ⟨i.1, Nat.lt_trans i.2 j.2⟩)).getD a
            rw [hregs ⟨i.1, Nat.lt_trans i.2 j.2⟩, Option.getD_some, hj]
            intro hEq
            have hinj := (enum c.state.1).injective (Subtype.ext (π.injective hEq))
            have : j.1 = i.1 := congrArg Fin.val hinj
            omega
        let c' : Config Q Atom r := ⟨t.dst, c.regs⟩
        have hstep : A.Step c (s, a) c' := ⟨t, ht, rfl, rfl, rfl, hguard, rfl⟩
        refine ⟨c', ⟨q₁, hq₁, hrun.append (.cons hstep (.nil c'))⟩,
          π * permOf y, ?_, ?_⟩
        · change (π * permOf y) • (orbOf y).1 = DataNerodeClass.mkClass (w ++ [(s, a)])
          rw [mul_smul, hpermOf y]
          change π • c.state.1.1.step (s, (enum c.state.1 j).1) =
            (DataNerodeClass.mkClass w).step (s, a)
          rw [← DataNerodeClass.step_equivariant, hπq]
          simp [actLetter, hj]
        · intro k
          have hidx : (c'.state.2 k) = c.state.2 ((enum c.state.1).symm
              ⟨permOf y (enum (orbOf y) k).1, by
                have hsub : permSupp (Atom := Atom) y ⊆ permSupp (Atom := Atom) c.state.1.1 := by
                  refine (DataNerodeClass.permSupp_step_subset c.state.1.1 s
                    (enum c.state.1 j).1).trans ?_
                  exact Finset.insert_subset_iff.mpr ⟨(enum c.state.1 j).2, Finset.Subset.refl _⟩
                apply hsub
                rw [hsupp_permOf y]
                exact Finset.mem_image_of_mem _ (enum (orbOf y) k).2⟩) := rfl
          change c.regs (c'.state.2 k) = some ((π * permOf y) (enum (orbOf y) k).1)
          rw [hidx, hregs]
          simp
      · push Not at hhit
        let aStar := freshAtom c.state.1
        let y := c.state.1.1.step (s, aStar)
        let o' := orbOf y
        let τ := permOf y
        let t := mkFreshRule c.state s
        have ht : t ∈ A.rules := Or.inr ⟨(c.state, s), rfl⟩
        have hguard : QFFormula.evalPartial (eqStructure Atom) c.regs a t.guard := by
          refine ⟨?_, ?_⟩
          · intro idx hidx
            have hsub : (freshGuard c.state.2).usedRegs ⊆ Finset.univ.image c.state.2 := by
              apply QFFormula.usedRegs_bigAnd_subset
              intro φ hφ
              rw [List.mem_ofFn] at hφ
              obtain ⟨i, rfl⟩ := hφ
              intro idx' hidx'
              simp only [QFFormula.usedRegs, Option.toFinset_none, Option.toFinset_some,
                Finset.empty_union, Finset.mem_singleton] at hidx'
              exact hidx' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (hsub hidx)
            rw [hregs k]; rfl
          · rw [QFFormula.evalTotal_bigAnd]
            intro φ hφ
            rw [List.mem_ofFn] at hφ
            obtain ⟨i, rfl⟩ := hφ
            change a ≠ (c.regs (c.state.2 i)).getD a
            rw [hregs i, Option.getD_some]
            exact hhit i
        let b : Atom := π⁻¹ a
        have hb_not : b ∉ permSupp (Atom := Atom) c.state.1.1 := by
          intro hb
          let j := (enum c.state.1).symm ⟨b, hb⟩
          have hj : (enum c.state.1 j).1 = b := by simp [j]
          exact hhit j (by rw [hj]; exact (π.apply_symm_apply a).symm)
        let πt : Equiv.Perm Atom := π * Equiv.swap aStar b
        have hπt_agree : ∀ z ∈ permSupp (Atom := Atom) c.state.1.1, πt z = π z := by
          intro z hz
          have hz1 : z ≠ aStar := fun h => hfreshAtom c.state.1 (by change aStar ∈ _; exact h ▸ hz)
          have hz2 : z ≠ b := fun h => hb_not (h ▸ hz)
          change π (Equiv.swap aStar b z) = π z
          rw [Equiv.swap_apply_of_ne_of_ne hz1 hz2]
        have hπt_aStar : πt aStar = a := by
          change π (Equiv.swap aStar b aStar) = a
          rw [Equiv.swap_apply_left]
          exact π.apply_symm_apply a
        have hπt_q : πt • c.state.1.1 = DataNerodeClass.mkClass (hL := hL) w := by
          rw [← hπq]
          exact smul_eq_of_agree_on_permSupp (Atom := Atom) hπt_agree
        let c' : Config Q Atom r := ⟨t.dst, Config.update c.regs t.store a⟩
        have hstep : A.Step c (s, a) c' := ⟨t, ht, rfl, rfl, rfl, hguard, rfl⟩
        refine ⟨c', ⟨q₁, hq₁, hrun.append (.cons hstep (.nil c'))⟩, πt * τ, ?_, ?_⟩
        · change (πt * τ) • o'.1 = DataNerodeClass.mkClass (w ++ [(s, a)])
          rw [mul_smul, hpermOf y]
          change πt • c.state.1.1.step (s, aStar) = (DataNerodeClass.mkClass w).step (s, a)
          rw [← DataNerodeClass.step_equivariant, hπt_q]
          simp [actLetter, hπt_aStar]
        · exact hfreshSpec c.state s c.regs π πt a hregs hπt_agree hπt_aStar
  have hAlang : A.language = L := by
    ext w
    obtain ⟨c, hc, π, hπq, -⟩ := hinv w
    constructor
    · rintro ⟨c', hc', hacc⟩
      have hceq : c' = c :=
        RegisterAutomaton.reachable_subsingleton_of_isDeterministic hAdet w hc' hc
      rw [hceq] at hacc
      have hacc' : π • c.state.1.1 ∈ DataNerodeClass.Accepting L hL := by
        rw [← DataNerodeClass.accepting_equivariant (hL := hL) π]
        exact Set.smul_mem_smul_set hacc
      rw [hπq] at hacc'
      exact (DataNerodeClass.mkClass_mem_accepting w).mp hacc'
    · intro hw
      refine ⟨c, hc, ?_⟩
      have hacc' : π • c.state.1.1 ∈ DataNerodeClass.Accepting L hL := by
        rw [hπq]
        exact (DataNerodeClass.mkClass_mem_accepting w).mpr hw
      rw [← DataNerodeClass.accepting_equivariant (hL := hL) π] at hacc'
      change c.state.1.1 ∈ DataNerodeClass.Accepting L hL
      exact Set.smul_mem_smul_set_iff.mp hacc'
  have hQcard : Nat.card Q ≤ l * r ^ r := by
    change Nat.card (Σ o : ↥reps, Fin (d o) ↪ Fin r) ≤ _
    rw [Nat.card_sigma]
    calc ∑ o : ↥reps, Nat.card (Fin (d o) ↪ Fin r) ≤ ∑ _o : ↥reps, r ^ r := by
            apply Finset.sum_le_sum
            intro o _
            have he := Nat.card_le_card_of_injective
              (fun f : Fin (d o) ↪ Fin r => (f : Fin (d o) → Fin r))
              Function.Embedding.coe_injective
            exact he.trans (by simpa [Nat.card_fun] using Nat.pow_le_pow_right hr_pos (hd_le o))
      _ = reps.card * r ^ r := by simp
      _ ≤ l * r ^ r := Nat.mul_le_mul_right _ hcard
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  have hn : Nat.card Q = n := (Nat.card_congr e).trans (Nat.card_fin n)
  exact ⟨n, hn ▸ hQcard, A.reindex e, A.isDeterministic_reindex e hAdet,
    (A.language_reindex e).trans hAlang⟩

/-- **Theorem 3 (reverse direction for equality atoms):** if an equivariant data language `L` over
equality atoms has an orbit-finite Myhill–Nerode quotient, then `L` is recognized by a syntactic
deterministic register automaton (with `r ≥ 1` registers). -/
theorem draRecognizable_of_orbitFinite_nerodeClass {Atom S : Type*} [Infinite Atom]
    [Finite S] {L : Language (S × Atom)} (hL : IsEquivariantLang (Equiv.Perm Atom) L)
    (hOF : OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set (DataNerodeClass L hL))) :
    IsDRARecognizable (eqStructure Atom) L := by
  classical
  obtain ⟨l, reps, hcard, hsub, hc⟩ :=
    (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mp hOF
  let r := max 1 (reps.sup fun q => (permSupp (Atom := Atom) q).card)
  have hdim (q : DataNerodeClass L hL) : (permSupp (Atom := Atom) q).card ≤ r := by
    obtain ⟨p, hp, π, rfl⟩ := hc q (Set.mem_univ _)
    change (permSupp (Atom := Atom) (π • p)).card ≤ r
    rw [permSupp_smul, Finset.card_image_of_injective _ π.injective]
    exact (Finset.le_sup (f := fun q => (permSupp (Atom := Atom) q).card) hp).trans
      (le_max_right _ _)
  have hr : 0 < r := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  obtain ⟨n, _, D, hD, hDL⟩ := exists_dra_of_nerode_bounds hL hr ⟨reps, hcard, hsub, hc⟩ hdim
  exact ⟨r, hr, Fin n, inferInstance, D, hD, hDL⟩

/-- **Theorem 3** (Klin, Lasota, and Toruńczyk, FoSSaCS 2021; Bojańczyk, Klin, and Lasota,
LMCS 2014, Thm. 3.8 & Thm. 6.4) for equality atoms: an equivariant data language `L` over
`(Atom, =)` is deterministically recognizable if and only if its Myhill–Nerode quotient is
orbit-finite. -/
theorem draRecognizable_iff_orbitFinite_nerodeClass {Atom S : Type*} [Infinite Atom]
    [Finite S] {L : Language (S × Atom)}
    (hL : IsEquivariantLang (Equiv.Perm Atom) L) :
    IsDRARecognizable (eqStructure Atom) L ↔
      OrbitFinite (Equiv.Perm Atom) Atom (Set.univ : Set (DataNerodeClass L hL)) := by
  classical
  constructor
  · intro hDRA
    obtain ⟨hL', hOF'⟩ := orbitFinite_nerodeClass_of_dra (oligomorphic_eqStructure Atom) hDRA
    obtain ⟨l, reps, hcard, -, hcov⟩ :=
      (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mp hOF'
    refine (orbitFinite_iff_exists_hasAtMostOrbits (fun _ => Set.smul_set_univ)).mpr
      ⟨l, reps.image fun x => ⟨x.toNerode⟩, Finset.card_image_le.trans hcard, Set.subset_univ _, ?_⟩
    intro x _
    obtain ⟨r, hr, π, hπ⟩ := hcov ⟨x.toNerode⟩ (Set.mem_univ _)
    refine ⟨⟨r.toNerode⟩, Finset.mem_image_of_mem _ hr, π.toEquiv, ?_⟩
    dsimp only at hπ ⊢
    apply DataNerodeClass.ext
    have h1 : (π • r).toNerode = x.toNerode := congrArg DataNerodeClass.toNerode hπ
    exact h1
  · exact draRecognizable_of_orbitFinite_nerodeClass hL

end Cslib.Automata.Register
