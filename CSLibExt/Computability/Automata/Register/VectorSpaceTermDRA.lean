/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.VectorSpaceDeterminization

/-!
# Syntactic Deterministic Collapse (`LinearTermDRA = LinearTermNRA ∩ co-LinearTermNRA`)
# over `(𝔽₂^(ℕ), +, 0)`

`VectorSpaceDeterminization` established that for every complementary pair of multi-register NRAs
over the infinite-dimensional `𝔽₂`-vector space `(ℕ →₀ ZMod 2, +, 0)`, the Myhill–Nerode quotient
is orbit-finite under `Aut(𝔽₂^(ℕ), +, 0)`. Combined with `orbitFinite_nerodeClass_iff_orbitFiniteDA`
(`MyhillNerode`), this immediately yields nominal deterministic collapse (`OrbitFiniteDA`).

On the syntactic side, `not_hasBoundedSubsupports_vecF2Structure` (`HierarchicalDiagonalCollapse`)
showed that raw copy-only stores (`r_i ← curr`) lack bounded real subsupports over `(𝔽₂^(ℕ), +, 0)`.
Over an algebraic `ω`-stable structure, however, the natural register update is a quantifier-free
definable term in the registers and current input (`r'_i ← ⊥ | r_j | curr | r_j + curr`). Over
purely relational hierarchies `(ℕ^(d+1), =₁, …, =_d, =)` there are no nontrivial terms, so term
updates coincide with copy-only stores; over `(𝔽₂^(ℕ), +, 0)` they allow storing `r_j + curr`.

This module formalizes syntactic linear-term register automata (`LinearTermRA`) over
`vecF2Structure` and proves full syntactic determinization:

* `exists_orbitFiniteDA_of_nra_and_coNra_vecF2`: nominal deterministic collapse (`OrbitFiniteDA`)
  for `NRA ∩ co-NRA` over `(𝔽₂^(ℕ), +, 0)`.
* `LinearTermRA`, `RegisterAutomaton.toLinearTermRA`: syntactic register automata with
  `QFFormula VecF2Sig r` guards and parallel affine-step register updates `StepExpr`, faithfully
  extending store-only `RegisterAutomaton vecF2Structure`.
* `linearTermDRA_iff_orbitFinite_nerodeClass_vecF2`: orbit-finite Myhill–Nerode characterization of
  deterministic `LinearTermRA` recognizability over `(𝔽₂^(ℕ), +, 0)` for finite `S`.
* `linearTermDRA_iff_linearTermNra_and_coNra_vecF2` and
  `exists_linearTermDRA_of_nra_and_coNra_vecF2`:
  `LinearTermDRA = LinearTermNRA ∩ co-LinearTermNRA` over `(𝔽₂^(ℕ), +, 0)`, and in particular every
  language `L ∈ NRA(𝔽₂^(ℕ), +, 0) ∩ co-NRA(𝔽₂^(ℕ), +, 0)` (along with `Lᶜ`) is recognized by an
  explicit syntactic `LinearTermDRA`.
* `not_homogeneous_vecF2Structure`, `isLinearTermDRARecognizable_fourSumZeroLang`, and
  `not_isNRARecognizable_fourSumZeroLang`: failure of arbitrary-tuple relational homogeneity on
  `vecF2Structure` and strict separation `LinearTermDRA ⊈ NRA` on four-letter zero-sum words.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

/-! ### Nominal deterministic collapse (`OrbitFiniteDA`) for `NRA ∩ co-NRA` over `(𝔽₂^(ℕ), +, 0)` -/

/-- **Orbit-finite deterministic automata for $\mathrm{NRA} \cap \mathrm{coNRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** If a data language $L$ over `vecF2Structure` and its
complement are both NRA-recognizable (`IsNRARecognizable`), then $L$ is accepted by an orbit-finite
deterministic nominal automaton (`OrbitFiniteDA VecF2Aut VecF2 S Q`). Klin, Lasota and Toruńczyk
(FoSSaCS 2021, §9) conjecture $\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ for all oligomorphic
$\omega$-stable atoms; this theorem concerns orbit-finite deterministic automata, not deterministic
register automata. -/
theorem exists_orbitFiniteDA_of_nra_and_coNra_vecF2.{u} {S : Type u}
    {L : Language (S × VecF2)}
    (hL : IsNRARecognizable vecF2Structure L)
    (hLc : IsNRARecognizable vecF2Structure Lᶜ) :
    ∃ (Q : Type u) (_ : MulAction VecF2Aut Q) (D : OrbitFiniteDA VecF2Aut VecF2 S Q),
      D.accepts = L := by
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_nra_and_coNra_vecF2 hL hLc
  simpa using (orbitFinite_nerodeClass_iff_orbitFiniteDA.{u, 0} hEqv).mp hOF

/-! ### Conjunction lists of quantifier-free guards -/

namespace QFFormula

/-- Conjunction of a list of quantifier-free formulas. -/
def conjList {Sig : ℕ → Type*} {r : ℕ} : List (QFFormula Sig r) → QFFormula Sig r
  | [] => .top
  | φ :: φs => .and φ (conjList φs)

theorem mem_usedRegs_conjList {Sig : ℕ → Type*} {r : ℕ} {φs : List (QFFormula Sig r)}
    {i : Fin r} :
    i ∈ (conjList φs).usedRegs ↔ ∃ φ ∈ φs, i ∈ φ.usedRegs := by
  induction φs with
  | nil => simp [conjList, usedRegs]
  | cons φ φs ih =>
    simp only [conjList, usedRegs, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

theorem evalTotal_conjList {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) {r : ℕ}
    (reg : Fin r → Atom) (x : Atom) (φs : List (QFFormula Sig r)) :
    evalTotal M reg x (conjList φs) ↔ ∀ φ ∈ φs, evalTotal M reg x φ := by
  induction φs with
  | nil => simp [conjList, evalTotal]
  | cons φ φs ih => simp [conjList, evalTotal, ih]

theorem evalPartial_conjList {Sig : ℕ → Type*} {Atom : Type*} (M : RelStructure Sig Atom) {r : ℕ}
    (regs : Fin r → Option Atom) (x : Atom) (φs : List (QFFormula Sig r)) :
    evalPartial M regs x (conjList φs) ↔ ∀ φ ∈ φs, evalPartial M regs x φ := by
  simp only [evalPartial, mem_usedRegs_conjList, evalTotal_conjList]
  constructor
  · rintro ⟨hdef, htot⟩ φ hφ
    exact ⟨fun i hi => hdef i ⟨φ, hφ, hi⟩, htot φ hφ⟩
  · intro h
    exact ⟨fun i ⟨φ, hφ, hi⟩ => (h φ hφ).1 i hi, fun φ hφ => (h φ hφ).2⟩

end QFFormula

/-! ### Linear-term register automata (`LinearTermRA`) over `(𝔽₂^(ℕ), +, 0)` -/

/-- A register-update expression over `VecF2`: clear the register ($\bot$), copy register $j$, store
the current input $x$, or store $r_j + x$. -/
inductive StepExpr (r : ℕ)
  | clear
  | keep (j : Fin r)
  | input
  | addInput (j : Fin r)
  deriving DecidableEq

namespace StepExpr

/-- Injective encoding of `StepExpr r` into `Bool ⊕ (Bool × Fin r)`, used for the `Finite` instance.
-/
def toSum {r : ℕ} : StepExpr r → Bool ⊕ (Bool × Fin r)
  | .clear => .inl false
  | .input => .inl true
  | .keep j => .inr (false, j)
  | .addInput j => .inr (true, j)

instance {r : ℕ} : Finite (StepExpr r) :=
  Finite.of_injective toSum fun a b h => by
    match a, b with
    | .clear, .clear => rfl
    | .input, .input => rfl
    | .keep _, .keep _ => exact congrArg StepExpr.keep (Prod.mk.inj (Sum.inr.inj h)).2
    | .addInput _, .addInput _ => exact congrArg StepExpr.addInput (Prod.mk.inj (Sum.inr.inj h)).2
    | .clear, .input => cases Sum.inl.inj h
    | .input, .clear => cases Sum.inl.inj h
    | .clear, .keep _ => cases h
    | .clear, .addInput _ => cases h
    | .input, .keep _ => cases h
    | .input, .addInput _ => cases h
    | .keep _, .clear => cases h
    | .keep _, .input => cases h
    | .keep _, .addInput _ => cases (Prod.mk.inj (Sum.inr.inj h)).1
    | .addInput _, .clear => cases h
    | .addInput _, .input => cases h
    | .addInput _, .keep _ => cases (Prod.mk.inj (Sum.inr.inj h)).1

/-- Evaluate a `StepExpr` on register contents `regs` and input vector `x`. -/
noncomputable def eval {r : ℕ} (regs : Fin r → Option VecF2) (x : VecF2) :
    StepExpr r → Option VecF2
  | .clear => none
  | .keep j => regs j
  | .input => some x
  | .addInput j => (regs j).map (· + x)

theorem eval_smul {r : ℕ} (g : VecF2Aut) (regs : Fin r → Option VecF2) (x : VecF2)
    (e : StepExpr r) :
    eval (g • regs) (g • x) e = Option.map (g • ·) (eval regs x e) := by
  cases e with
  | clear => rfl
  | keep j => rfl
  | input => rfl
  | addInput j =>
    change ((regs j).map (g • ·)).map (· + g • x) = ((regs j).map (· + x)).map (g • ·)
    cases regs j with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      exact congrArg some (VecF2.aut_add g v x).symm

end StepExpr

/-- Transition rule of a `LinearTermRA` with `r` registers over `vecF2Structure`. -/
structure LinearTermRule (Q S : Type*) (r : ℕ) where
  src : Q
  label : S
  guard : QFFormula VecF2Sig r
  upd : Fin r → StepExpr r
  dst : Q

/-- Nondeterministic register automaton over `vecF2Structure` with parallel affine-step register
updates `upd : Fin r → StepExpr r`. -/
structure LinearTermRA (S Q : Type*) (r : ℕ) where
  init : Set Q
  accept : Set Q
  rules : Set (LinearTermRule Q S r)
  rules_finite : rules.Finite

namespace LinearTermRA

variable {S Q Q' : Type*} {r : ℕ}

/-- Apply a parallel register update `upd : Fin r → StepExpr r`. -/
noncomputable def applyUpd (regs : Fin r → Option VecF2) (upd : Fin r → StepExpr r) (x : VecF2) :
    Fin r → Option VecF2 :=
  fun i => StepExpr.eval regs x (upd i)

theorem applyUpd_smul (g : VecF2Aut) (regs : Fin r → Option VecF2)
    (upd : Fin r → StepExpr r) (x : VecF2) :
    applyUpd (g • regs) upd (g • x) = g • applyUpd regs upd x :=
  funext fun i => StepExpr.eval_smul g regs x (upd i)

/-- Single transition step of `A : LinearTermRA S Q r`. -/
def Step (A : LinearTermRA S Q r) (c : Config Q VecF2 r) (p : S × VecF2)
    (c' : Config Q VecF2 r) : Prop :=
  ∃ t ∈ A.rules, t.src = c.state ∧ t.label = p.1 ∧ t.dst = c'.state ∧
    QFFormula.evalPartial vecF2Structure c.regs p.2 t.guard ∧
    c'.regs = applyUpd c.regs t.upd p.2

/-- Multi-step run relation of `A : LinearTermRA S Q r`. -/
inductive Run (A : LinearTermRA S Q r) :
    Config Q VecF2 r → List (S × VecF2) → Config Q VecF2 r → Prop
  | nil (c : Config Q VecF2 r) : A.Run c [] c
  | cons {c₁ c₂ c₃ : Config Q VecF2 r} {p : S × VecF2} {w : List (S × VecF2)} :
      A.Step c₁ p c₂ → A.Run c₂ w c₃ → A.Run c₁ (p :: w) c₃

theorem Run.append {A : LinearTermRA S Q r} {c₁ c₂ c₃ : Config Q VecF2 r}
    {u v : List (S × VecF2)} (h₁ : A.Run c₁ u c₂) (h₂ : A.Run c₂ v c₃) :
    A.Run c₁ (u ++ v) c₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem run_append_iff {A : LinearTermRA S Q r} {c₁ c₃ : Config Q VecF2 r}
    {u v : List (S × VecF2)} :
    A.Run c₁ (u ++ v) c₃ ↔ ∃ c₂, A.Run c₁ u c₂ ∧ A.Run c₂ v c₃ := by
  induction u generalizing c₁ with
  | nil => exact ⟨fun h => ⟨c₁, .nil c₁, h⟩, fun ⟨_, h₁, h₂⟩ => by cases h₁; exact h₂⟩
  | cons p u ih =>
    constructor
    · intro h
      cases h with
      | cons hs hr =>
        obtain ⟨c₂, h₁, h₂⟩ := ih.mp hr
        exact ⟨c₂, .cons hs h₁, h₂⟩
    · rintro ⟨c₂, h₁, h₂⟩
      cases h₁ with
      | cons hs hr => exact .cons hs (ih.mpr ⟨c₂, hr, h₂⟩)

/-- Configurations reachable from initial states along `w`. -/
def reachable (A : LinearTermRA S Q r) (w : List (S × VecF2)) : Set (Config Q VecF2 r) :=
  {c | ∃ q₀ ∈ A.init, A.Run (Config.init q₀) w c}

/-- Language accepted from configuration `c`. -/
def configLang (A : LinearTermRA S Q r) (c : Config Q VecF2 r) : Language (S × VecF2) :=
  {w | ∃ c', A.Run c w c' ∧ c'.state ∈ A.accept}

/-- Data language recognized by `A`. -/
def language (A : LinearTermRA S Q r) : Language (S × VecF2) :=
  {w | ∃ q₀ ∈ A.init, ∃ cf, A.Run (Config.init q₀) w cf ∧ cf.state ∈ A.accept}

theorem leftQuotient_language (A : LinearTermRA S Q r) (u : List (S × VecF2)) :
    A.language.leftQuotient u = ⋃ c ∈ A.reachable u, A.configLang c := by
  ext v
  constructor
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    obtain ⟨cm, h₁, h₂⟩ := run_append_iff.mp hr
    exact Set.mem_iUnion₂.mpr ⟨cm, ⟨q₀, hq₀, h₁⟩, cf, h₂, hacc⟩
  · intro hv
    obtain ⟨cm, ⟨q₀, hq₀, h₁⟩, cf, h₂, hacc⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨q₀, hq₀, cf, run_append_iff.mpr ⟨cm, h₁, h₂⟩, hacc⟩

theorem step_aut (A : LinearTermRA S Q r) (g : VecF2Aut) {c c' : Config Q VecF2 r}
    {p : S × VecF2} :
    A.Step (g • c) (actLetter g p) (g • c') ↔ A.Step c p c' := by
  constructor
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    refine ⟨t, ht, hsrc, hlab, hdst,
      (QFFormula.evalPartial_aut vecF2Structure g c.regs p.2 t.guard).mp hg, ?_⟩
    have h1 : g • c'.regs = g • applyUpd c.regs t.upd p.2 := by
      rw [← applyUpd_smul]; exact hregs
    exact MulAction.injective g h1
  · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
    refine ⟨t, ht, hsrc, hlab, hdst,
      (QFFormula.evalPartial_aut vecF2Structure g c.regs p.2 t.guard).mpr hg, ?_⟩
    change g • c'.regs = applyUpd (g • c.regs) t.upd (g • p.2)
    rw [applyUpd_smul, hregs]

theorem run_aut (A : LinearTermRA S Q r) (g : VecF2Aut) {c c' : Config Q VecF2 r}
    {w : List (S × VecF2)} :
    A.Run (g • c) (actWord g w) (g • c') ↔ A.Run c w c' := by
  constructor
  · intro h
    induction w generalizing c with
    | nil =>
      generalize ha₁ : g • c = a₁ at h
      generalize ha₂ : g • c' = a₂ at h
      cases h with
      | nil _ =>
        have hc : c = c' := MulAction.injective g (ha₁.trans ha₂.symm)
        subst hc; exact .nil _
    | cons p w ih =>
      cases h with
      | @cons _ cm _ _ _ hs hr =>
        have hcm : cm = g • (g⁻¹ • cm) := (smul_inv_smul g cm).symm
        rw [hcm] at hs hr
        exact .cons ((A.step_aut g).mp hs) (ih hr)
  · intro h
    induction h with
    | nil _ => exact .nil _
    | cons hs _ ih => exact .cons ((A.step_aut g).mpr hs) ih

theorem configLang_smul (A : LinearTermRA S Q r) (g : VecF2Aut) (c : Config Q VecF2 r) :
    A.configLang (g • c) = actLang g (A.configLang c) := by
  ext w
  rw [mem_actLang_iff]
  change (∃ cf, A.Run (g • c) w cf ∧ cf.state ∈ A.accept) ↔
    (∃ cf, A.Run c (actWord g⁻¹ w) cf ∧ cf.state ∈ A.accept)
  constructor
  · rintro ⟨cf, hr, hacc⟩
    have hcf : cf = g • (g⁻¹ • cf) := (smul_inv_smul g cf).symm
    have hw : w = actWord g (actWord g⁻¹ w) := (actWord_cancel_inv g w).symm
    rw [hcf, hw] at hr
    exact ⟨g⁻¹ • cf, (A.run_aut g).mp hr, hacc⟩
  · rintro ⟨cf, hr, hacc⟩
    have hw : w = actWord g (actWord g⁻¹ w) := (actWord_cancel_inv g w).symm
    rw [hw]
    exact ⟨g • cf, (A.run_aut g).mpr hr, hacc⟩

theorem language_equivariant (A : LinearTermRA S Q r) :
    IsEquivariantLang VecF2Aut A.language := by
  rw [isEquivariantLang_iff]
  intro g w
  change (∃ q₀ ∈ A.init, ∃ cf, A.Run (Config.init q₀) (actWord g w) cf ∧ cf.state ∈ A.accept) ↔
    (∃ q₀ ∈ A.init, ∃ cf, A.Run (Config.init q₀) w cf ∧ cf.state ∈ A.accept)
  constructor
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    have hinit : g • (Config.init q₀ : Config Q VecF2 r) = Config.init q₀ :=
      Config.ext rfl (funext fun _ => rfl)
    have hcf : cf = g • (g⁻¹ • cf) := (smul_inv_smul g cf).symm
    rw [← hinit, hcf] at hr
    exact ⟨q₀, hq₀, g⁻¹ • cf, (A.run_aut g).mp hr, hacc⟩
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    have hinit : g • (Config.init q₀ : Config Q VecF2 r) = Config.init q₀ :=
      Config.ext rfl (funext fun _ => rfl)
    exact ⟨q₀, hq₀, g • cf, hinit ▸ (A.run_aut g).mpr hr, hacc⟩

theorem reachable_finite [Finite Q] (A : LinearTermRA S Q r) (w : List (S × VecF2)) :
    (A.reachable w).Finite := by
  induction w using List.reverseRecOn with
  | nil =>
    have hsub : A.reachable [] ⊆ Config.init '' A.init := by
      rintro c ⟨q₀, hq₀, hr⟩; cases hr; exact ⟨q₀, hq₀, rfl⟩
    exact (Set.toFinite A.init).image Config.init |>.subset hsub
  | append_singleton u p ih =>
    have hsub : A.reachable (u ++ [p]) ⊆
        ⋃ c ∈ A.reachable u, (fun t : LinearTermRule Q S r =>
          (⟨t.dst, applyUpd c.regs t.upd p.2⟩ : Config Q VecF2 r)) '' A.rules := by
      rintro c' ⟨q₀, hq₀, hr⟩
      obtain ⟨c, h₁, h₂⟩ := run_append_iff.mp hr
      cases h₂ with
      | cons hs hnil =>
        cases hnil
        obtain ⟨t, ht, _, _, hdst, _, hregs⟩ := hs
        exact Set.mem_biUnion ⟨q₀, hq₀, h₁⟩ ⟨t, ht, Config.ext hdst hregs.symm⟩
    exact (ih.biUnion fun c _ => A.rules_finite.image _).subset hsub

/-- Syntactic determinism for `LinearTermRA`: unique initial state, and any two rules from the same
`(src, label)` with jointly satisfiable guards agree in both `upd` and `dst`. -/
def IsDeterministic (A : LinearTermRA S Q r) : Prop :=
  (∃! q, q ∈ A.init) ∧
    ∀ t₁ ∈ A.rules, ∀ t₂ ∈ A.rules,
      t₁.src = t₂.src → t₁.label = t₂.label →
      QFFormula.Satisfiable vecF2Structure (.and t₁.guard t₂.guard) →
      t₁.upd = t₂.upd ∧ t₁.dst = t₂.dst

theorem step_unique_of_isDeterministic {A : LinearTermRA S Q r} (hdet : A.IsDeterministic)
    {c c₁ c₂ : Config Q VecF2 r} {p : S × VecF2}
    (h₁ : A.Step c p c₁) (h₂ : A.Step c p c₂) : c₁ = c₂ := by
  obtain ⟨t₁, ht₁, hsrc₁, hlab₁, hdst₁, hg₁, hregs₁⟩ := h₁
  obtain ⟨t₂, ht₂, hsrc₂, hlab₂, hdst₂, hg₂, hregs₂⟩ := h₂
  have hsat := QFFormula.satisfiable_and_of_evalPartial hg₁ hg₂
  obtain ⟨hupd, hdst⟩ := hdet.2 t₁ ht₁ t₂ ht₂ (hsrc₁.trans hsrc₂.symm) (hlab₁.trans hlab₂.symm) hsat
  exact Config.ext (hdst₁.symm.trans (hdst.trans hdst₂)) (hregs₁.trans (hupd ▸ hregs₂.symm))

theorem reachable_subsingleton_of_isDeterministic {A : LinearTermRA S Q r}
    (hdet : A.IsDeterministic) (w : List (S × VecF2)) :
    (A.reachable w).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  induction w using List.reverseRecOn generalizing c₁ c₂ with
  | nil =>
    obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
    obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
    cases hr₁; cases hr₂
    obtain ⟨q₀, _, huniq⟩ := hdet.1
    rw [huniq q₁ hq₁, huniq q₂ hq₂]
  | append_singleton u p ih =>
    obtain ⟨q₁, hq₁, hr₁⟩ := hc₁
    obtain ⟨q₂, hq₂, hr₂⟩ := hc₂
    obtain ⟨m₁, hm₁, hl₁⟩ := run_append_iff.mp hr₁
    obtain ⟨m₂, hm₂, hl₂⟩ := run_append_iff.mp hr₂
    cases hl₁ with
    | cons hs₁ hn₁ =>
      cases hn₁
      cases hl₂ with
      | cons hs₂ hn₂ =>
        cases hn₂
        have hm := ih ⟨q₁, hq₁, hm₁⟩ ⟨q₂, hq₂, hm₂⟩
        subst hm
        exact step_unique_of_isDeterministic hdet hs₁ hs₂

/-- Reindexing control states along `e : Q ≃ Q'`. -/
def reindex (e : Q ≃ Q') (A : LinearTermRA S Q r) : LinearTermRA S Q' r where
  init := e '' A.init
  accept := e '' A.accept
  rules := (fun t => ⟨e t.src, t.label, t.guard, t.upd, e t.dst⟩) '' A.rules
  rules_finite := A.rules_finite.image _

theorem language_reindex (e : Q ≃ Q') (A : LinearTermRA S Q r) :
    (A.reindex e).language = A.language := by
  have hstep : ∀ {c₁ c₂ : Config Q VecF2 r} {p : S × VecF2},
      (A.reindex e).Step ⟨e c₁.state, c₁.regs⟩ p ⟨e c₂.state, c₂.regs⟩ ↔ A.Step c₁ p c₂ := by
    intro c₁ c₂ p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hg, hregs⟩
      exact ⟨t, ht, e.injective hsrc, hlab, e.injective hdst, hg, hregs⟩
    · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
      exact ⟨_, ⟨t, ht, rfl⟩, congrArg e hsrc, hlab, congrArg e hdst, hg, hregs⟩
  have hrun : ∀ {c₁ c₂ : Config Q VecF2 r} {w : List (S × VecF2)},
      (A.reindex e).Run ⟨e c₁.state, c₁.regs⟩ w ⟨e c₂.state, c₂.regs⟩ ↔ A.Run c₁ w c₂ := by
    intro c₁ c₂ w
    constructor
    · intro h
      induction w generalizing c₁ with
      | nil =>
        generalize hc₁' : (⟨e c₁.state, c₁.regs⟩ : Config Q' VecF2 r) = a₁ at h
        generalize hc₂' : (⟨e c₂.state, c₂.regs⟩ : Config Q' VecF2 r) = a₂ at h
        cases h with
        | nil _ =>
          have hEq := hc₁'.trans hc₂'.symm
          have hc : c₁ = c₂ := Config.ext (e.injective (congrArg Config.state hEq))
            (congrArg (Config.regs (Q := Q')) hEq)
          subst hc; exact .nil _
      | cons p w ih =>
        cases h with
        | @cons _ cm _ _ _ hs hr =>
          let cm' : Config Q VecF2 r := ⟨e.symm cm.state, cm.regs⟩
          have hcm : cm = ⟨e cm'.state, cm'.regs⟩ := by cases cm; simp [cm']
          rw [hcm] at hs hr
          exact .cons (hstep.mp hs) (ih hr)
    · intro h
      induction h with
      | nil _ => exact .nil _
      | cons hs _ ih => exact .cons (hstep.mpr hs) ih
  ext w
  change (∃ q₀' ∈ e '' A.init, ∃ cf, (A.reindex e).Run (Config.init q₀') w cf ∧
    cf.state ∈ e '' A.accept) ↔
    (∃ q₀ ∈ A.init, ∃ cf, A.Run (Config.init q₀) w cf ∧ cf.state ∈ A.accept)
  constructor
  · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, cf, hr, qf, hqf, hEqf⟩
    let cf' : Config Q VecF2 r := ⟨qf, cf.regs⟩
    have hcf : cf = ⟨e cf'.state, cf'.regs⟩ := Config.ext hEqf.symm rfl
    rw [hcf] at hr
    exact ⟨q₀, hq₀, cf', hrun.mp hr, hqf⟩
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, ⟨e cf.state, cf.regs⟩, hrun.mpr hr, ⟨cf.state, hacc, rfl⟩⟩

theorem isDeterministic_reindex (e : Q ≃ Q') {A : LinearTermRA S Q r}
    (hdet : A.IsDeterministic) : (A.reindex e).IsDeterministic := by
  refine ⟨?_, ?_⟩
  · obtain ⟨q₀, hq₀, huniq⟩ := hdet.1
    exact ⟨e q₀, ⟨q₀, hq₀, rfl⟩, fun _ ⟨q, hq, hEq⟩ => hEq ▸ congrArg e (huniq q hq)⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hsrc hlab hsat
    obtain ⟨hu, hd⟩ := hdet.2 t₁ ht₁ t₂ ht₂ (e.injective hsrc) hlab hsat
    exact ⟨hu, congrArg e hd⟩

end LinearTermRA

/-- A data language over `vecF2Structure` is `LinearTermNRA`-recognizable if it is recognized by
some `LinearTermRA` with a positive number of registers and finitely many control states. -/
def IsLinearTermNRARecognizable {S : Type*} (L : Language (S × VecF2)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : LinearTermRA S Q r),
    A.language = L

/-- A data language over `vecF2Structure` is `LinearTermDRA`-recognizable if it is recognized by
some deterministic `LinearTermRA` with a positive number of registers and finitely many control
states. -/
def IsLinearTermDRARecognizable {S : Type*} (L : Language (S × VecF2)) : Prop :=
  ∃ (r : ℕ) (_ : 0 < r) (Q : Type) (_ : Finite Q) (A : LinearTermRA S Q r),
    A.IsDeterministic ∧ A.language = L

theorem IsLinearTermDRARecognizable.toNRA {S : Type*} {L : Language (S × VecF2)}
    (h : IsLinearTermDRARecognizable L) : IsLinearTermNRARecognizable L := by
  obtain ⟨r, hr, Q, hQ, A, -, hL⟩ := h
  exact ⟨r, hr, Q, hQ, A, hL⟩

theorem isLinearTermDRARecognizable_of_finite {S Q : Type*} [Finite Q] {r : ℕ} (hr : 0 < r)
    (A : LinearTermRA S Q r) (hdet : A.IsDeterministic) :
    IsLinearTermDRARecognizable A.language := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨r, hr, Fin n, inferInstance, A.reindex e, A.isDeterministic_reindex e hdet,
    A.language_reindex e⟩

/-! ### Faithful embedding of store-only `RegisterAutomaton vecF2Structure` into `LinearTermRA` -/

/-- Translate an optional single-register store `Option (Fin r)` into a parallel `StepExpr` update.
-/
def storeToStepUpd {r : ℕ} : Option (Fin r) → (Fin r → StepExpr r)
  | none => fun j => .keep j
  | some i => fun j => if j = i then .input else .keep j

/-- Embed a standard store-only `RegisterAutomaton vecF2Structure S Q r` into `LinearTermRA S Q r`.
-/
def RegisterAutomaton.toLinearTermRA {S Q : Type*} {r : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q r) : LinearTermRA S Q r where
  init := A.init
  accept := A.accept
  rules := (fun t => ⟨t.src, t.label, t.guard, storeToStepUpd t.store, t.dst⟩) '' A.rules
  rules_finite := A.rules_finite.image _

theorem RegisterAutomaton.language_toLinearTermRA {S Q : Type*} {r : ℕ}
    (A : RegisterAutomaton vecF2Structure S Q r) :
    A.toLinearTermRA.language = A.language := by
  have hupd : ∀ (regs : Fin r → Option VecF2) (st : Option (Fin r)) (x : VecF2),
      LinearTermRA.applyUpd regs (storeToStepUpd st) x = Config.update regs st x := by
    intro regs st x; funext j
    cases st with
    | none => rfl
    | some i =>
      by_cases hij : j = i
      · subst hij; simp [LinearTermRA.applyUpd, storeToStepUpd, StepExpr.eval, Config.update]
      · simp [LinearTermRA.applyUpd, storeToStepUpd, StepExpr.eval, Config.update, hij]
  have hstep : ∀ {c₁ c₂ : Config Q VecF2 r} {p : S × VecF2},
      A.toLinearTermRA.Step c₁ p c₂ ↔ A.Step c₁ p c₂ := by
    intro c₁ c₂ p
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hg, hregs⟩
      exact ⟨t, ht, hsrc, hlab, hdst, hg, hregs.trans (hupd _ _ _)⟩
    · rintro ⟨t, ht, hsrc, hlab, hdst, hg, hregs⟩
      exact ⟨_, ⟨t, ht, rfl⟩, hsrc, hlab, hdst, hg, hregs.trans (hupd _ _ _).symm⟩
  have hrun : ∀ {c₁ c₂ : Config Q VecF2 r} {w : List (S × VecF2)},
      A.toLinearTermRA.Run c₁ w c₂ ↔ A.Run c₁ w c₂ := by
    intro c₁ c₂ w
    constructor
    · intro h; induction h with
      | nil _ => exact .nil _
      | cons hs _ ih => exact .cons (hstep.mp hs) ih
    · intro h; induction h with
      | nil _ => exact .nil _
      | cons hs _ ih => exact .cons (hstep.mpr hs) ih
  ext w
  rw [RegisterAutomaton.mem_language_iff]
  change (∃ q₀ ∈ A.init, ∃ cf, A.toLinearTermRA.Run (Config.init q₀) w cf ∧ cf.state ∈ A.accept) ↔ _
  exact ⟨fun ⟨q₀, hq₀, cf, hr, hacc⟩ => ⟨q₀, hq₀, cf, hrun.mp hr, hacc⟩,
    fun ⟨q₀, hq₀, cf, hr, hacc⟩ => ⟨q₀, hq₀, cf, hrun.mpr hr, hacc⟩⟩

theorem IsNRARecognizable.toLinearTermNRA {S : Type*} {L : Language (S × VecF2)}
    (h : IsNRARecognizable vecF2Structure L) : IsLinearTermNRARecognizable L := by
  obtain ⟨r, hr, Q, hQ, A, rfl⟩ := h
  exact ⟨r, hr, Q, hQ, A.toLinearTermRA, A.language_toLinearTermRA⟩

/-! ### Forward direction & Split theorem for `LinearTermRA` -/

/-- Every `LinearTermDRA`-recognizable data language over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ is
equivariant and has an orbit-finite Myhill–Nerode quotient. -/
theorem orbitFinite_nerodeClass_of_linearTermDRA_vecF2 {S : Type*}
    {L : Language (S × VecF2)} (hDRA : IsLinearTermDRARecognizable L) :
    ∃ hEqv : IsEquivariantLang VecF2Aut L,
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hEqv)) := by
  classical
  obtain ⟨r, _, Q, _, A, hdet, rfl⟩ := hDRA
  refine ⟨A.language_equivariant, ?_⟩
  -- Map each `q : DataNerodeClass A.language _` to the unique `Option (Config Q VecF2 r)`?
  -- Careful: two prefixes reaching DIFFERENT configurations can still have the SAME Nerode class,
  -- so instead map `Option (Config Q VecF2 r)` onto reachable Nerode classes, OR map each `c` in
  -- `Option (Config Q VecF2 r)` that is reachable along SOME `w` to `[w]_L`!
  let OptC := Option (Config Q VecF2 r)
  have hOpt_orb : HasAtMostOrbits VecF2Aut (Set.univ : Set OptC)
      (1 + vecF2ConfigOrbitBound (Nat.card Q) r) := by
    obtain ⟨reps, hrcard, _, hrcov⟩ := hasAtMostOrbits_config_vecF2 Q r
    refine ⟨insert none (reps.image some), ?_, Set.subset_univ _, ?_⟩
    · calc (insert none (reps.image some)).card
          ≤ (reps.image some).card + 1 := Finset.card_insert_le _ _
        _ ≤ reps.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ 1 + vecF2ConfigOrbitBound (Nat.card Q) r := by omega
    · intro oc _
      cases oc with
      | none => exact ⟨none, Finset.mem_insert_self _ _, 1, rfl⟩
      | some c =>
        obtain ⟨c₀, hc₀, g, rfl⟩ := hrcov c (Set.mem_univ c)
        exact ⟨some c₀, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc₀), g, rfl⟩
  let reachOpt (w : List (S × VecF2)) : OptC :=
    if h : (A.reachable w).Nonempty then some h.choose else none
  have hreachOpt_spec : ∀ w,
      (∀ c ∈ A.reachable w, reachOpt w = some c) ∧
      (A.reachable w = ∅ → reachOpt w = none) := by
    intro w
    constructor
    · intro c hc
      have hne : (A.reachable w).Nonempty := ⟨c, hc⟩
      simp only [reachOpt, hne, ↓reduceDIte]
      exact congrArg some
        (LinearTermRA.reachable_subsingleton_of_isDeterministic hdet w hne.choose_spec hc)
    · intro hemp
      have hnot : ¬ (A.reachable w).Nonempty := fun ⟨c, hc⟩ => by rw [hemp] at hc; exact hc
      simp [reachOpt, hnot]
  have hnerode_of_eq : ∀ u v, reachOpt u = reachOpt v →
      A.language.leftQuotient u = A.language.leftQuotient v := by
    intro u v hEq
    rw [A.leftQuotient_language u, A.leftQuotient_language v]
    rcases (A.reachable u).eq_empty_or_nonempty with hu0 | ⟨cu, hcu⟩
    · have hv0 : A.reachable v = ∅ := by
        by_contra hv_ne
        obtain ⟨cv, hcv⟩ := Set.nonempty_iff_ne_empty.mpr hv_ne
        have := ((hreachOpt_spec u).2 hu0).symm.trans (hEq.trans ((hreachOpt_spec v).1 cv hcv))
        cases this
      rw [hu0, hv0]
    · have hru := (hreachOpt_spec u).1 cu hcu
      have hrv : reachOpt v = some cu := hEq.symm.trans hru
      have hv_ne : (A.reachable v).Nonempty := by
        by_contra hnot
        have hemp := Set.not_nonempty_iff_eq_empty.mp hnot
        have := ((hreachOpt_spec v).2 hemp).symm.trans hrv
        cases this
      obtain ⟨cv, hcv⟩ := hv_ne
      have hcu_cv : cu = cv := Option.some.inj (hrv.symm.trans ((hreachOpt_spec v).1 cv hcv))
      subst hcu_cv
      have hu_eq : A.reachable u = {cu} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨hcu, fun c hc => LinearTermRA.reachable_subsingleton_of_isDeterministic hdet u hc hcu⟩
      have hv_eq : A.reachable v = {cu} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨hcv, fun c hc => LinearTermRA.reachable_subsingleton_of_isDeterministic hdet v hc hcv⟩
      rw [hu_eq, hv_eq]
  have hreachOpt_eqv : ∀ (g : VecF2Aut) w, reachOpt (actWord g w) = g • reachOpt w := by
    intro g w
    have hmem_iff : ∀ c, g • c ∈ A.reachable (actWord g w) ↔ c ∈ A.reachable w := by
      intro c
      change (∃ q₀ ∈ A.init, A.Run (Config.init q₀) (actWord g w) (g • c)) ↔
        (∃ q₀ ∈ A.init, A.Run (Config.init q₀) w c)
      constructor
      · rintro ⟨q₀, hq₀, hr⟩
        have hinit : g • (Config.init q₀ : Config Q VecF2 r) = Config.init q₀ :=
          Config.ext rfl (funext fun _ => rfl)
        rw [← hinit] at hr
        exact ⟨q₀, hq₀, (A.run_aut g).mp hr⟩
      · rintro ⟨q₀, hq₀, hr⟩
        have hinit : g • (Config.init q₀ : Config Q VecF2 r) = Config.init q₀ :=
          Config.ext rfl (funext fun _ => rfl)
        exact ⟨q₀, hq₀, hinit ▸ (A.run_aut g).mpr hr⟩
    rcases (A.reachable w).eq_empty_or_nonempty with hw0 | ⟨c, hc⟩
    · have hgw0 : A.reachable (actWord g w) = ∅ := by
        ext c'
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hc'
        have : g⁻¹ • c' ∈ A.reachable w := (hmem_iff (g⁻¹ • c')).mp (by simpa using hc')
        rw [hw0] at this; exact this
      rw [(hreachOpt_spec _).2 hgw0, (hreachOpt_spec w).2 hw0]; rfl
    · rw [(hreachOpt_spec w).1 c hc, (hreachOpt_spec _).1 (g • c) ((hmem_iff c).mpr hc)]; rfl
  let Rset : Set OptC := Set.range reachOpt
  have hR_orb : HasAtMostOrbits VecF2Aut Rset (1 + vecF2ConfigOrbitBound (Nat.card Q) r) := by
    obtain ⟨reps, hrcard, _, hrcov⟩ := hOpt_orb
    let hit := reps.filter fun r₀ => ∃ oc ∈ Rset, oc ∈ MulAction.orbit VecF2Aut r₀
    have hch : ∀ r₀ ∈ hit, ∃ oc ∈ Rset, oc ∈ MulAction.orbit VecF2Aut r₀ :=
      fun r₀ hr₀ => (Finset.mem_filter.mp hr₀).2
    choose pick hpick_R hpick_orb using hch
    refine ⟨hit.attach.image fun r₀ => pick r₀.1 r₀.2, ?_, ?_, ?_⟩
    · calc (hit.attach.image fun r₀ => pick r₀.1 r₀.2).card
          ≤ hit.attach.card := Finset.card_image_le
        _ = hit.card := Finset.card_attach
        _ ≤ reps.card := Finset.card_filter_le _ _
        _ ≤ 1 + vecF2ConfigOrbitBound (Nat.card Q) r := hrcard
    · intro oc hoc
      obtain ⟨r₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hoc)
      exact hpick_R r₀.1 r₀.2
    · intro oc hoc
      obtain ⟨r₀, hr₀, g, rfl⟩ := hrcov oc (Set.mem_univ _)
      have hr_hit : r₀ ∈ hit := Finset.mem_filter.mpr ⟨hr₀, g • r₀, hoc, g, rfl⟩
      obtain ⟨σ, hσ⟩ := hpick_orb r₀ hr_hit
      refine ⟨pick r₀ hr_hit, Finset.mem_image.mpr ⟨⟨r₀, hr_hit⟩, Finset.mem_attach _ _, rfl⟩,
        g * σ⁻¹, ?_⟩
      change (g * σ⁻¹) • pick r₀ hr_hit = g • r₀
      have hσ' : σ • r₀ = pick r₀ hr_hit := hσ
      rw [← hσ', mul_smul, inv_smul_smul]
  -- Now map `OptC` to `DataNerodeClass` on `Rset`!
  let toNerode : OptC → DataNerodeClass A.language A.language_equivariant := fun oc =>
    if h : oc ∈ Rset then DataNerodeClass.mkClass h.choose
    else DataNerodeClass.mkClass []
  have htoNerode_spec : ∀ w, toNerode (reachOpt w) = DataNerodeClass.mkClass w := by
    intro w
    have hmem : reachOpt w ∈ Rset := ⟨w, rfl⟩
    simp only [toNerode, hmem, ↓reduceDIte]
    exact DataNerodeClass.ext (Quotient.sound (hnerode_of_eq hmem.choose w hmem.choose_spec))
  have hImg := hR_orb.image (f := toNerode) fun g oc => by
    by_cases hoc : oc ∈ Rset
    · obtain ⟨w, rfl⟩ := hoc
      rw [← hreachOpt_eqv, htoNerode_spec (actWord g w), htoNerode_spec w]
      rfl
    · have hgoc : g • oc ∉ Rset := by
        rintro ⟨w, hw⟩
        exact hoc ⟨actWord g⁻¹ w, by rw [hreachOpt_eqv, hw, inv_smul_smul]⟩
      simp only [toNerode, hoc, hgoc, ↓reduceDIte]
      rfl
  have hcov_univ : toNerode '' Rset = Set.univ := by
    ext ⟨q⟩
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    induction q using Quotient.inductionOn with
    | _ w => exact ⟨reachOpt w, ⟨w, rfl⟩, htoNerode_spec w⟩
  rw [hcov_univ] at hImg
  exact (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨_, hImg⟩

/-! ### Split theorem for complementary `LinearTermRA`s over `(𝔽₂^(ℕ), +, 0)` -/

private theorem supports_configLang_linearTerm {S Q : Type*} {r : ℕ}
    (A : LinearTermRA S Q r) (c : Config Q VecF2 r) :
    MulAction.Supports VecF2Aut (c.atoms : Set VecF2) (DataWord.ofLang (A.configLang c)) := by
  intro g hg
  have hgc : g • c = c := Config.ext rfl (funext fun i => by
    change Option.map (g • ·) (c.regs i) = c.regs i
    cases h : c.regs i with
    | none => rfl
    | some a =>
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩
      exact congrArg some (hg (Finset.mem_coe.mpr ha)))
  have h1 := A.configLang_smul g c
  rw [hgc] at h1
  exact (DataWord.smul_ofLang g (A.configLang c)).trans (congrArg DataWord.ofLang h1.symm)

private def configLinearTermFSSet {S Q : Type*} {r : ℕ}
    (A : LinearTermRA S Q r) (c : Config Q VecF2 r) :
    DclFSSet VecF2Aut VecF2 (DataWord S VecF2) where
  carrier := DataWord.ofLang (A.configLang c)
  finiteSupport := ⟨c.atoms, supports_configLang_linearTerm A c⟩

private theorem configLinearTermFSSet_smul {S Q : Type*} {r : ℕ}
    (A : LinearTermRA S Q r) (g : VecF2Aut) (c : Config Q VecF2 r) :
    configLinearTermFSSet A (g • c) = g • configLinearTermFSSet A c := by
  ext w
  change w ∈ DataWord.ofLang (A.configLang (g • c)) ↔ w ∈ g • DataWord.ofLang (A.configLang c)
  rw [A.configLang_smul, DataWord.smul_ofLang]

private theorem card_clSupp_configLinearTermFSSet_le {S Q : Type*} {r : ℕ}
    (A : LinearTermRA S Q r) (c : Config Q VecF2 r) :
    (VecF2.modClosureSystem_vecF2.clSupp (configLinearTermFSSet A c)).card ≤ 2 ^ r := by
  have hsup : MulAction.Supports VecF2Aut (c.atoms : Set VecF2) (configLinearTermFSSet A c) :=
    DclFSSet.supports_iff_carrier.mpr (supports_configLang_linearTerm A c)
  have hsub := VecF2.modClosureSystem_vecF2.clSupp_subset_cl hsup
  calc (VecF2.modClosureSystem_vecF2.clSupp (configLinearTermFSSet A c)).card
      ≤ (VecF2.addSpan c.atoms).card := Finset.card_le_card hsub
    _ ≤ 2 ^ c.atoms.card := VecF2.card_addSpan_le c.atoms
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) c.card_atoms_le

/-- Let $A$ and $B$ be `LinearTermRA`s with finite state types $Q_1$, $Q_2$ and $r_1$, $r_2$
registers, such that the language of $B$ is the complement of the language of $A$. Then the
Myhill–Nerode quotient of the language of $A$ has at most
$\mathrm{vecF2NerodeOrbitBound}(|Q_1|, r_1, |Q_2|, r_2)$ orbits under
$\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem hasAtMostOrbits_nerodeClass_of_complementary_linearTermNras_vecF2
    {S Q₁ Q₂ : Type*} [Finite Q₁] [Finite Q₂] {r₁ r₂ : ℕ}
    (A : LinearTermRA S Q₁ r₁) (B : LinearTermRA S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) :
    HasAtMostOrbits VecF2Aut
      (Set.univ : Set (DataNerodeClass A.language A.language_equivariant))
      (vecF2NerodeOrbitBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) := by
  classical
  let L := A.language
  have hL_eqv := A.language_equivariant
  have hLc_eqv : IsEquivariantLang VecF2Aut Lᶜ := hcompl ▸ B.language_equivariant
  let cfgToFS : Config Q₁ VecF2 r₁ ⊕ Config Q₂ VecF2 r₂ →
      DclFSSet VecF2Aut VecF2 (DataWord S VecF2)
    | .inl c => configLinearTermFSSet A c
    | .inr c => configLinearTermFSSet B c
  have hcfg_eqv : ∀ (g : VecF2Aut) (c : Config Q₁ VecF2 r₁ ⊕ Config Q₂ VecF2 r₂),
      cfgToFS (g • c) = g • cfgToFS c := by
    intro g c; cases c with
    | inl c => exact configLinearTermFSSet_smul A g c
    | inr c => exact configLinearTermFSSet_smul B g c
  let ℱ := Set.range cfgToFS
  have hℱinv : ∀ g : VecF2Aut, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ := by
    rintro g _ ⟨c, rfl⟩; exact ⟨g • c, hcfg_eqv g c⟩
  have hCorb : HasAtMostOrbits VecF2Aut
      (Set.univ : Set (Config Q₁ VecF2 r₁ ⊕ Config Q₂ VecF2 r₂))
      (vecF2ConfigOrbitBound (Nat.card Q₁) r₁ + vecF2ConfigOrbitBound (Nat.card Q₂) r₂) := by
    have hsum := (hasAtMostOrbits_config_vecF2 Q₁ r₁).sum (hasAtMostOrbits_config_vecF2 Q₂ r₂)
    have huniv : (Sum.inl '' (Set.univ : Set (Config Q₁ VecF2 r₁)) ∪
        Sum.inr '' (Set.univ : Set (Config Q₂ VecF2 r₂))) = Set.univ := by
      ext c; cases c <;> simp
    rwa [huniv] at hsum
  have hℱorb : HasAtMostOrbits VecF2Aut ℱ
      (vecF2ConfigOrbitBound (Nat.card Q₁) r₁ + vecF2ConfigOrbitBound (Nat.card Q₂) r₂) := by
    simpa [ℱ, Set.image_univ] using hCorb.image hcfg_eqv
  have hℱdim : ∀ F ∈ ℱ, (VecF2.modClosureSystem_vecF2.clSupp F).card ≤ 2 ^ max r₁ r₂ := by
    rintro _ ⟨c, rfl⟩
    cases c with
    | inl c =>
      exact (card_clSupp_configLinearTermFSSet_le A c).trans
        (Nat.pow_le_pow_right (by decide) (le_max_left r₁ r₂))
    | inr c =>
      exact (card_clSupp_configLinearTermFSSet_le B c).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right r₁ r₂))
  have hSplitsOrb := VecF2.modClosureSystem_vecF2.hasAtMostOrbits_splits hℱinv hℱorb hℱdim
  have hwordSplit : ∀ v : List (S × VecF2),
      IsSplit (DclFSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) :=
      Set.disjoint_left.mpr fun _ hw₁ hw₂ => hw₂ hw₁
    have hcov : DataWord.ofLang (L.leftQuotient v) ∪ DataWord.ofLang (Lᶜ.leftQuotient v) =
        Set.univ := by
      ext w; simp only [Set.mem_union, DataWord.mem_ofLang, Language.mem_leftQuotient,
        Set.mem_univ, iff_true]; exact Classical.em _
    have hAfin := A.reachable_finite v
    have hBfin := B.reachable_finite v
    refine ⟨hcov, hdisj, ?_, ?_⟩
    · refine ⟨hAfin.toFinset.image fun c => DataWord.ofLang (A.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configLinearTermFSSet A c, ⟨Sum.inl c, rfl⟩, rfl⟩
      · ext w
        rw [DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (A.leftQuotient_language v)
        change (w.toList ∈ L.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ A.reachable v, (A.configLang c : Set (List (S × VecF2)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (A.configLang c),
              Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (B.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨configLinearTermFSSet B c, ⟨Sum.inr c, rfl⟩, rfl⟩
      · ext w
        rw [← hcompl, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (B.leftQuotient_language v)
        change (w.toList ∈ B.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ B.reachable v, (B.configLang c : Set (List (S × VecF2)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (B.configLang c),
              Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩⟩
  let toSplit : DataNerodeClass L hL_eqv →
      Set (DataWord S VecF2) × Set (DataWord S VecF2) := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (fun u v huv => by
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z; exact not_congr ((nerodeRel_iff.mp huv) z)
        exact Prod.ext (congrArg DataWord.ofLang h1) (congrArg DataWord.ofLang h2))
      q.toNerode
  have htoSplit_eqv : ∀ (g : VecF2Aut) (q : DataNerodeClass L hL_eqv),
      toSplit (g • q) = g • toSplit q := by
    rintro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × VecF2)),
          IsEquivariantLang VecF2Aut K →
          DataWord.ofLang (K.leftQuotient (actWord g v)) =
            g • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK; ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK g⁻¹ (actWord g v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hLc_eqv)
  have htoSplit_inj : Set.InjOn toSplit (Set.univ : Set (DataNerodeClass L hL_eqv)) := by
    rintro ⟨q₁⟩ _ ⟨q₂⟩ _ hEq
    induction q₁ using Quotient.inductionOn with
    | _ v₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ v₂ =>
        exact DataNerodeClass.ext (Quotient.sound
          (DataWord.ofLang_injective (congrArg Prod.fst hEq)))
  exact hSplitsOrb.of_injOn htoSplit_eqv (fun ⟨q⟩ _ => by
      induction q using Quotient.inductionOn with
      | _ v => exact hwordSplit v)
    htoSplit_inj (fun _ _ _ => Set.mem_univ _)

theorem orbitFinite_nerodeClass_of_linearTermNra_and_coNra_vecF2 {S : Type*}
    {L : Language (S × VecF2)}
    (hL : IsLinearTermNRARecognizable L)
    (hLc : IsLinearTermNRARecognizable Lᶜ) :
    ∃ hEqv : IsEquivariantLang VecF2Aut L,
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hEqv)) := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  subst hAL
  refine ⟨A.language_equivariant, ?_⟩
  exact (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr
    ⟨_, hasAtMostOrbits_nerodeClass_of_complementary_linearTermNras_vecF2 A B hBL⟩

/-! ### Synthesizing a `LinearTermDRA` from an orbit-finite Nerode quotient -/

instance instDclNominalSetDataNerodeClassVecF2 {S : Type*} {L : Language (S × VecF2)}
    (hL : IsEquivariantLang VecF2Aut L) :
    DclNominalSet VecF2Aut VecF2 (DataNerodeClass L hL) where
  finiteSupport := fun ⟨q⟩ =>
    Quotient.inductionOn q (fun v => ⟨wordAtoms v, fun g hg => by
      change DataNerodeClass.mkClass (actWord g v) = DataNerodeClass.mkClass v
      rw [actWord_eq_self_of_fix_wordAtoms fun a ha => hg (Finset.mem_coe.mpr ha)]⟩)

/-- For a finite label set $S$, every equivariant data language over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ whose Myhill–Nerode quotient is orbit-finite is recognized by
a deterministic `LinearTermRA` (`IsLinearTermDRARecognizable`). -/
theorem linearTermDRA_of_orbitFinite_nerodeClass_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)} (hL : IsEquivariantLang VecF2Aut L)
    (hOF : OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hL))) :
    IsLinearTermDRARecognizable L := by
  classical
  let _ : DclNominalSet VecF2Aut VecF2 (DataNerodeClass L hL) :=
    instDclNominalSetDataNerodeClassVecF2 hL
  let sys := VecF2.modClosureSystem_vecF2
  let nzSupp (q : DataNerodeClass L hL) : Finset VecF2 := (sys.clSupp q).erase 0
  have hclSupp_isSub : ∀ q : DataNerodeClass L hL, VecF2.IsSubspace2 (sys.clSupp q) :=
    fun q => VecF2.addSpan_eq_self_iff.mp (sys.isClosed_clSupp q)
  have hinsert_nz : ∀ q : DataNerodeClass L hL, insert (0 : VecF2) (nzSupp q) = sys.clSupp q :=
    fun q => Finset.insert_erase (hclSupp_isSub q).1
  have hsupp_nz : ∀ q : DataNerodeClass L hL,
      MulAction.Supports VecF2Aut (nzSupp q : Set VecF2) q := by
    intro q g hg
    refine sys.clSupp_supports q g fun {v} hv => ?_
    have hv' : v ∈ insert (0 : VecF2) (nzSupp q) := (hinsert_nz q).symm ▸ Finset.mem_coe.mp hv
    rcases Finset.mem_insert.mp hv' with rfl | hnz
    · exact VecF2.aut_zero g
    · exact hg (Finset.mem_coe.mpr hnz)
  have hnz_smul : ∀ (g : VecF2Aut) (q : DataNerodeClass L hL),
      nzSupp (g • q) = (nzSupp q).image (g • ·) := by
    intro g q
    ext y
    simp only [nzSupp, sys.clSupp_smul, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hy0, x, hx, rfl⟩
      refine ⟨x, ⟨fun hx0 => hy0 (hx0 ▸ VecF2.aut_zero g), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      exact ⟨fun h0 => hx0 (MulAction.injective g (h0.trans (VecF2.aut_zero g).symm)), x, hx, rfl⟩
  let q_init := DataNerodeClass.mkClass (L := L) (hL := hL) []
  have hnz_init : nzSupp q_init = ∅ := by
    have hsup0 : MulAction.Supports VecF2Aut ((∅ : Finset VecF2) : Set VecF2) q_init :=
      fun _ _ => rfl
    have hsub : sys.clSupp q_init ⊆ VecF2.addSpan ∅ := sys.clSupp_subset_cl hsup0
    have hspan0 : VecF2.addSpan ∅ = {0} := by
      ext v; simp [VecF2.addSpan]
    ext v
    simp only [nzSupp, Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro hv0 hv
    exact hv0 (Finset.mem_singleton.mp (hspan0 ▸ hsub hv))
  have hnz_step : ∀ (q : DataNerodeClass L hL) (s : S) (x : VecF2)
      {w : VecF2}, w ∈ nzSupp (q.step (s, x)) →
      w ∈ nzSupp q ∨ w = x ∨ ∃ u ∈ nzSupp q, w = u + x := by
    intro q s x w hw
    have hw_ne0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have hw_cl : w ∈ sys.clSupp (q.step (s, x)) := (Finset.mem_erase.mp hw).2
    have hstep_sup : MulAction.Supports VecF2Aut
        ((insert x (sys.clSupp q) : Finset VecF2) : Set VecF2) (q.step (s, x)) := by
      intro g hg
      have hgx : g • x = x := hg (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hgq : g • q = q := sys.clSupp_supports q g fun {u} hu =>
        hg (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hu)))
      change g • DataNerodeClass.step q (s, x) = DataNerodeClass.step q (s, x)
      rw [← DataNerodeClass.step_equivariant]
      change DataNerodeClass.step (g • q) (s, g • x) = _
      rw [hgq, hgx]
    have hsub := sys.clSupp_subset_cl hstep_sup hw_cl
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hsub
    have hT_sub : T ⊆ insert x (sys.clSupp q) := Finset.mem_powerset.mp hT
    by_cases hxT : x ∈ T
    · have hsum : (∑ v ∈ T, v) = (∑ v ∈ T.erase x, v) + x := by
        conv_lhs => rw [← Finset.insert_erase hxT]
        rw [Finset.sum_insert (Finset.notMem_erase x T), add_comm]
      have hu_mem : (∑ v ∈ T.erase x, v) ∈ sys.clSupp q :=
        (hclSupp_isSub q).sum_mem _ id fun v hv =>
          (Finset.mem_insert.mp (hT_sub (Finset.erase_subset x T hv))).resolve_left
            (Finset.mem_erase.mp hv).1
      by_cases hu0 : (∑ v ∈ T.erase x, v) = 0
      · right; left; rw [hsum, hu0, zero_add]
      · right; right; exact ⟨_, Finset.mem_erase.mpr ⟨hu0, hu_mem⟩, hsum⟩
    · left
      refine Finset.mem_erase.mpr ⟨hw_ne0, (hclSupp_isSub q).sum_mem _ id fun v hv => ?_⟩
      exact (Finset.mem_insert.mp (hT_sub hv)).resolve_left (fun hEq => hxT (hEq ▸ hv))
  -- Finite set of orbit representatives containing `q_init`.
  obtain ⟨_, ⟨oreps₀, _, _, horeps₀_cov⟩⟩ :=
    (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mp hOF
  let reps : Finset (DataNerodeClass L hL) := insert q_init oreps₀
  have hreps_cov : ∀ q : DataNerodeClass L hL, ∃ o ∈ reps, ∃ g : VecF2Aut, g • o = q := by
    intro q
    obtain ⟨o, ho, g, rfl⟩ := horeps₀_cov q (Set.mem_univ q)
    exact ⟨o, Finset.mem_insert_of_mem ho, g, rfl⟩
  let Q_syn := {o // o ∈ reps}
  let q₀ : Q_syn := ⟨q_init, Finset.mem_insert_self _ _⟩
  let d (o : Q_syn) : ℕ := (nzSupp o.1).card
  let R : ℕ := max 1 (reps.sup fun q => (nzSupp q).card)
  have hR_pos : 0 < R := Nat.lt_of_lt_of_le (by decide) (le_max_left 1 _)
  have hd_le : ∀ o : Q_syn, d o ≤ R := fun o =>
    (Finset.le_sup (f := fun q => (nzSupp q).card) o.2).trans (le_max_right 1 _)
  let enum (o : Q_syn) : Fin (d o) ≃ ↥(nzSupp o.1) :=
    (Fintype.equivFinOfCardEq (by simp [d])).symm
  let vec (o : Q_syn) (k : Fin (d o)) : VecF2 := (enum o k).1
  let regIdx (o : Q_syn) (k : Fin (d o)) : Fin R := ⟨k.1, lt_of_lt_of_le k.2 (hd_le o)⟩
  have hregIdx_inj : ∀ o, Function.Injective (regIdx o) := fun o _ _ h =>
    Fin.ext (by simpa [regIdx] using congrArg Fin.val h)
  have hvec_mem : ∀ o k, vec o k ∈ nzSupp o.1 := fun o k => (enum o k).2
  have hvec_ne0 : ∀ o k, vec o k ≠ 0 := fun o k => (Finset.mem_erase.mp (hvec_mem o k)).1
  have hvec_inj : ∀ o, Function.Injective (vec o) := fun o _ _ h =>
    (enum o).injective (Subtype.ext h)
  let canonRegs (o : Q_syn) : Fin R → Option VecF2 := fun i =>
    if hi : i.1 < d o then some (vec o ⟨i.1, hi⟩) else none
  have hcanon_q₀ : canonRegs q₀ = (Config.init q₀).regs := by
    funext i
    have hd0 : d q₀ = 0 := by simp [d, q₀, hnz_init]
    simp [canonRegs, hd0, Config.init]
  have hcanon_regIdx : ∀ o k, canonRegs o (regIdx o k) = some (vec o k) := fun o k => by
    simp [canonRegs, regIdx, k.2]
  -- Three input cases per `(o, s)`: zero (`0`), register hit (`vec o k`), or fresh.
  let InputCase (o : Q_syn) := Unit ⊕ Fin (d o) ⊕ Unit
  let freshCoord (o : Q_syn) : ℕ := ((sys.clSupp o.1).biUnion Finsupp.support).sup id + 1
  let freshVec (o : Q_syn) : VecF2 := VecF2.stdBasis (freshCoord o)
  have hfreshVec_notMem : ∀ o : Q_syn, freshVec o ∉ sys.clSupp o.1 := by
    intro o hmem
    have h1 : freshCoord o ∈ (freshVec o).support :=
      Finsupp.mem_support_iff.mpr (by simp [freshVec, VecF2.stdBasis])
    have h2 : freshCoord o ≤ ((sys.clSupp o.1).biUnion Finsupp.support).sup id :=
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨freshVec o, hmem, h1⟩)
    dsimp [freshCoord] at h2
    omega
  let repInput (o : Q_syn) : InputCase o → VecF2
    | .inl () => 0
    | .inr (.inl k) => vec o k
    | .inr (.inr ()) => freshVec o
  -- Base guard on `o`: all `r_{regIdx o k}` are defined, nonzero, and pairwise distinct.
  let nzGuards (o : Q_syn) : List (QFFormula VecF2Sig R) :=
    (List.finRange (d o)).map fun k => .neg (.rel .zero ![some (regIdx o k)])
  let neqGuards (o : Q_syn) : List (QFFormula VecF2Sig R) :=
    (List.finRange (d o)).flatMap fun k₁ =>
      ((List.finRange (d o)).filter (· ≠ k₁)).map fun k₂ =>
        .neg (.eq (some (regIdx o k₁)) (some (regIdx o k₂)))
  let inputGuards (o : Q_syn) : InputCase o → List (QFFormula VecF2Sig R)
    | .inl () => [.rel .zero ![none]]
    | .inr (.inl k) => [.eq none (some (regIdx o k))]
    | .inr (.inr ()) =>
        .neg (.rel .zero ![none]) ::
          (List.finRange (d o)).map fun k => .neg (.eq none (some (regIdx o k)))
  let caseGuard (o : Q_syn) (ic : InputCase o) : QFFormula VecF2Sig R :=
    QFFormula.conjList (nzGuards o ++ neqGuards o ++ inputGuards o ic)
  -- Mutual exclusivity of `caseGuard o ic₁` and `caseGuard o ic₂` for `ic₁ ≠ ic₂`!
  have hnot_sat_ne : ∀ (o : Q_syn) {ic₁ ic₂ : InputCase o}, ic₁ ≠ ic₂ →
      ¬ QFFormula.Satisfiable vecF2Structure (.and (caseGuard o ic₁) (caseGuard o ic₂)) := by
    intro o ic₁ ic₂ hne ⟨reg, x, hboth⟩
    obtain ⟨h₁, h₂⟩ := hboth
    rw [QFFormula.evalTotal_conjList] at h₁ h₂
    have hreg_nz : ∀ k : Fin (d o), reg (regIdx o k) ≠ 0 := by
      intro k
      have hm : (.neg (.rel .zero ![some (regIdx o k)]) : QFFormula VecF2Sig R) ∈
          nzGuards o ++ neqGuards o ++ inputGuards o ic₁ :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_finRange k)))
      exact h₁ _ hm
    have hreg_neq : ∀ {k₁ k₂ : Fin (d o)}, k₁ ≠ k₂ → reg (regIdx o k₁) ≠ reg (regIdx o k₂) := by
      intro k₁ k₂ hk
      have hm : (.neg (.eq (some (regIdx o k₁)) (some (regIdx o k₂))) : QFFormula VecF2Sig R) ∈
          nzGuards o ++ neqGuards o ++ inputGuards o ic₁ := by
        apply List.mem_append_left; apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨k₁, List.mem_finRange k₁, List.mem_map.mpr ⟨k₂, ?_, rfl⟩⟩
        simp [List.mem_finRange, hk.symm]
      exact h₁ _ hm
    have hin₁ : ∀ φ ∈ inputGuards o ic₁, QFFormula.evalTotal vecF2Structure reg x φ :=
      fun φ hφ => h₁ φ (List.mem_append_right _ hφ)
    have hin₂ : ∀ φ ∈ inputGuards o ic₂, QFFormula.evalTotal vecF2Structure reg x φ :=
      fun φ hφ => h₂ φ (List.mem_append_right _ hφ)
    rcases ic₁ with ⟨⟩ | (k₁ | ⟨⟩) <;> rcases ic₂ with ⟨⟩ | (k₂ | ⟨⟩)
    · exact hne rfl
    · have hx0 : x = 0 := hin₁ (.rel .zero ![none]) (by simp [inputGuards])
      have hxk : x = reg (regIdx o k₂) :=
        hin₂ (.eq none (some (regIdx o k₂))) (by simp [inputGuards])
      exact hreg_nz k₂ (hxk.symm.trans hx0)
    · have hx0 : x = 0 := hin₁ (.rel .zero ![none]) (by simp [inputGuards])
      have hxn0 : x ≠ 0 := hin₂ (.neg (.rel .zero ![none])) (by simp [inputGuards])
      exact hxn0 hx0
    · have hxk : x = reg (regIdx o k₁) :=
        hin₁ (.eq none (some (regIdx o k₁))) (by simp [inputGuards])
      have hx0 : x = 0 := hin₂ (.rel .zero ![none]) (by simp [inputGuards])
      exact hreg_nz k₁ (hxk.symm.trans hx0)
    · have hk_ne : k₁ ≠ k₂ := fun h => hne (by subst h; rfl)
      have hx₁ : x = reg (regIdx o k₁) :=
        hin₁ (.eq none (some (regIdx o k₁))) (by simp [inputGuards])
      have hx₂ : x = reg (regIdx o k₂) :=
        hin₂ (.eq none (some (regIdx o k₂))) (by simp [inputGuards])
      exact hreg_neq hk_ne (hx₁.symm.trans hx₂)
    · have hx₁ : x = reg (regIdx o k₁) :=
        hin₁ (.eq none (some (regIdx o k₁))) (by simp [inputGuards])
      have hxk_ne : x ≠ reg (regIdx o k₁) :=
        hin₂ (.neg (.eq none (some (regIdx o k₁))))
          (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange k₁)))
      exact hxk_ne hx₁
    · have hxn0 : x ≠ 0 := hin₁ (.neg (.rel .zero ![none])) (by simp [inputGuards])
      have hx0 : x = 0 := hin₂ (.rel .zero ![none]) (by simp [inputGuards])
      exact hxn0 hx0
    · have hxk_ne : x ≠ reg (regIdx o k₂) :=
        hin₁ (.neg (.eq none (some (regIdx o k₂))))
          (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange k₂)))
      have hx₂ : x = reg (regIdx o k₂) :=
        hin₂ (.eq none (some (regIdx o k₂))) (by simp [inputGuards])
      exact hxk_ne hx₂
    · exact hne rfl
  -- Evaluation of `caseGuard o ic` at `canonRegs o`!
  have heval_canon_iff : ∀ (o : Q_syn) (x : VecF2) (ic : InputCase o),
      QFFormula.evalPartial vecF2Structure (canonRegs o) x (caseGuard o ic) ↔
        match ic with
        | .inl () => x = 0
        | .inr (.inl k) => x = vec o k
        | .inr (.inr ()) => x ≠ 0 ∧ ∀ k : Fin (d o), x ≠ vec o k := by
    intro o x ic
    have hbase : ∀ φ ∈ nzGuards o ++ neqGuards o,
        QFFormula.evalPartial vecF2Structure (canonRegs o) x φ := by
      intro φ hφ
      rcases List.mem_append.mp hφ with hnz | hneq
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hnz
        refine ⟨fun i hi => ?_, ?_⟩
        · have hi_eq : i = regIdx o k := by
            simp only [QFFormula.usedRegs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
            obtain ⟨j, hj⟩ := hi
            fin_cases j
            exact Finset.mem_singleton.mp hj
          rw [hi_eq, hcanon_regIdx]; rfl
        · change ¬ ((canonRegs o (regIdx o k)).getD x = 0)
          rw [hcanon_regIdx]; exact hvec_ne0 o k
      · obtain ⟨k₁, -, hk₂_mem⟩ := List.mem_flatMap.mp hneq
        obtain ⟨k₂, hk₂_flt, rfl⟩ := List.mem_map.mp hk₂_mem
        have hk_ne : k₂ ≠ k₁ := by simpa using (List.mem_filter.mp hk₂_flt).2
        refine ⟨fun i hi => ?_, ?_⟩
        · simp only [QFFormula.usedRegs, Finset.mem_union, Option.mem_toFinset,
            Option.mem_def, Option.some.injEq] at hi
          rcases hi with rfl | rfl <;> rw [hcanon_regIdx] <;> rfl
        · change ¬ ((canonRegs o (regIdx o k₁)).getD x = (canonRegs o (regIdx o k₂)).getD x)
          rw [hcanon_regIdx, hcanon_regIdx]
          exact fun h => hk_ne.symm (hvec_inj o h)
    rw [QFFormula.evalPartial_conjList]
    constructor
    · intro hall
      cases ic with
      | inl u =>
        cases u
        have h := hall (.rel .zero ![none]) (List.mem_append_right _ (by simp [inputGuards]))
        exact h.2
      | inr rest =>
        cases rest with
        | inl k =>
          have h := hall (.eq none (some (regIdx o k)))
            (List.mem_append_right _ (by simp [inputGuards]))
          have htot : x = (canonRegs o (regIdx o k)).getD x := h.2
          rwa [hcanon_regIdx] at htot
        | inr u =>
          cases u
          refine ⟨?_, fun k => ?_⟩
          · exact (hall (.neg (.rel .zero ![none]))
              (List.mem_append_right _ (by simp [inputGuards]))).2
          · have h := hall (.neg (.eq none (some (regIdx o k))))
              (List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_map_of_mem (List.mem_finRange k))))
            have htot : ¬ (x = (canonRegs o (regIdx o k)).getD x) := h.2
            rwa [hcanon_regIdx] at htot
    · intro hcond φ hφ
      rcases List.mem_append.mp hφ with hb | hin
      · exact hbase φ hb
      · cases ic with
        | inl u =>
          cases u
          rw [List.mem_singleton.mp hin]
          refine ⟨fun i hi => ?_, hcond⟩
          simp only [QFFormula.usedRegs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
          obtain ⟨j, hj⟩ := hi; fin_cases j; simp at hj
        | inr rest =>
          cases rest with
          | inl k =>
            rw [List.mem_singleton.mp hin]
            refine ⟨fun i hi => ?_, ?_⟩
            · simp only [QFFormula.usedRegs, Finset.mem_union, Option.mem_toFinset,
                Option.mem_def, reduceCtorEq, Option.some.injEq, false_or] at hi
              rw [← hi, hcanon_regIdx]; rfl
            · change x = (canonRegs o (regIdx o k)).getD x
              rw [hcanon_regIdx]; exact hcond
          | inr u =>
            cases u
            rcases List.mem_cons.mp hin with rfl | hmem_map
            · refine ⟨fun i hi => ?_, hcond.1⟩
              simp only [QFFormula.usedRegs, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
              obtain ⟨j, hj⟩ := hi; fin_cases j; simp at hj
            · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hmem_map
              refine ⟨fun i hi => ?_, ?_⟩
              · simp only [QFFormula.usedRegs, Finset.mem_union, Option.mem_toFinset,
                  Option.mem_def, reduceCtorEq, Option.some.injEq, false_or] at hi
                rw [← hi, hcanon_regIdx]; rfl
              · change ¬ (x = (canonRegs o (regIdx o k)).getD x)
                rw [hcanon_regIdx]; exact hcond.2 k
  -- Transitivity on fresh inputs fixing `sys.clSupp o.1` pointwise!
  have hex_fresh_fix : ∀ (o : Q_syn) {x₀ : VecF2},
      x₀ ≠ 0 → (∀ k : Fin (d o), x₀ ≠ vec o k) →
      ∃ σ : VecF2Aut, (∀ v ∈ sys.clSupp o.1, σ • v = v) ∧ σ • freshVec o = x₀ := by
    intro o x₀ hx0 hxk
    have hx₀_not : x₀ ∉ sys.clSupp o.1 := by
      intro hx_cl
      have hx_nz : x₀ ∈ nzSupp o.1 := Finset.mem_erase.mpr ⟨hx0, hx_cl⟩
      let k₀ := (enum o).symm ⟨x₀, hx_nz⟩
      have hk₀ : vec o k₀ = x₀ := congrArg Subtype.val ((enum o).apply_symm_apply ⟨x₀, hx_nz⟩)
      exact hxk k₀ hk₀.symm
    let M_top := (((sys.clSupp o.1 ∪ {freshVec o, x₀}).biUnion Finsupp.support).sup id) + 1
    have hvan : ∀ v ∈ sys.clSupp o.1 ∪ {freshVec o, x₀}, v M_top = 0 := by
      intro v hv
      by_contra hne
      have hm : M_top ≤ ((sys.clSupp o.1 ∪ {freshVec o, x₀}).biUnion Finsupp.support).sup id :=
        Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hne⟩)
      omega
    obtain ⟨τ₁, hτ₁_fix, hτ₁_fr⟩ := VecF2.exists_aut_move_to_fresh_basis (hclSupp_isSub o.1)
      (hfreshVec_notMem o) (k := M_top)
      (fun u hu => hvan u (Finset.mem_union_left _ hu))
      (hvan _ (Finset.mem_union_right _ (by simp)))
    obtain ⟨τ₂, hτ₂_fix, hτ₂_x₀⟩ := VecF2.exists_aut_move_to_fresh_basis (hclSupp_isSub o.1)
      hx₀_not (k := M_top)
      (fun u hu => hvan u (Finset.mem_union_left _ hu))
      (hvan _ (Finset.mem_union_right _ (by simp)))
    refine ⟨τ₂⁻¹ * τ₁, fun v hv => ?_, ?_⟩
    · rw [mul_smul, hτ₁_fix v hv, inv_smul_eq_iff, hτ₂_fix v hv]
    · rw [mul_smul, hτ₁_fr, inv_smul_eq_iff, hτ₂_x₀]
  -- Transition target `(dstOf o s ic, updOf o s ic)` for each `(o, s, ic)`!
  have hstep_choice : ∀ (o : Q_syn) (s : S) (ic : InputCase o),
      ∃ (o' : Q_syn) (upd : Fin R → StepExpr R) (τ : VecF2Aut),
        τ • o'.1 = o.1.step (s, repInput o ic) ∧
        LinearTermRA.applyUpd (canonRegs o) upd (repInput o ic) = τ • canonRegs o' := by
    intro o s ic
    let b := repInput o ic
    obtain ⟨o'_val, ho'_mem, τ, hτ⟩ := hreps_cov (o.1.step (s, b))
    let o' : Q_syn := ⟨o'_val, ho'_mem⟩
    have hex_expr : ∀ i : Fin R,
        ∃ e : StepExpr R, StepExpr.eval (canonRegs o) b e = (τ • canonRegs o') i := by
      intro i
      change ∃ e : StepExpr R, StepExpr.eval (canonRegs o) b e = Option.map (τ • ·) (canonRegs o' i)
      by_cases hi : i.1 < d o'
      · have hrhs : Option.map (τ • ·) (canonRegs o' i) = some (τ • vec o' ⟨i.1, hi⟩) := by
          simp [canonRegs, hi]
        rw [hrhs]
        let w := τ • vec o' ⟨i.1, hi⟩
        have hw_nz : w ∈ nzSupp (o.1.step (s, b)) := by
          rw [← hτ, hnz_smul]
          exact Finset.mem_image_of_mem _ (hvec_mem o' ⟨i.1, hi⟩)
        rcases hnz_step o.1 s b hw_nz with hw_in | hw_eq | ⟨u, hu_in, hw_sum⟩
        · let k := (enum o).symm ⟨w, hw_in⟩
          have hk : vec o k = w := congrArg Subtype.val ((enum o).apply_symm_apply ⟨w, hw_in⟩)
          refine ⟨.keep (regIdx o k), ?_⟩
          change canonRegs o (regIdx o k) = some w
          rw [hcanon_regIdx, hk]
        · exact ⟨.input, congrArg some hw_eq.symm⟩
        · let k := (enum o).symm ⟨u, hu_in⟩
          have hk : vec o k = u := congrArg Subtype.val ((enum o).apply_symm_apply ⟨u, hu_in⟩)
          refine ⟨.addInput (regIdx o k), ?_⟩
          change (canonRegs o (regIdx o k)).map (· + b) = some w
          rw [hcanon_regIdx, Option.map_some, hk, hw_sum]
      · have hrhs : Option.map (τ • ·) (canonRegs o' i) = none := by simp [canonRegs, hi]
        rw [hrhs]
        exact ⟨.clear, rfl⟩
    choose upd hupd using hex_expr
    exact ⟨o', upd, τ, hτ, funext hupd⟩
  choose dstOf updOf tauOf htauOf hupdOf using hstep_choice
  -- Package all rules over the finite index type `Idx := Σ o : Q_syn, S × InputCase o`.
  let Idx := Σ o : Q_syn, S × InputCase o
  have _ : Finite Q_syn := inferInstance
  have _ : ∀ o : Q_syn, Finite (InputCase o) := fun _ => inferInstance
  have _ : Finite Idx := inferInstance
  let mkRule (idx : Idx) : LinearTermRule Q_syn S R :=
    ⟨idx.1, idx.2.1, caseGuard idx.1 idx.2.2,
      updOf idx.1 idx.2.1 idx.2.2, dstOf idx.1 idx.2.1 idx.2.2⟩
  let A : LinearTermRA S Q_syn R :=
    { init := {q₀}
      accept := {o | o.1 ∈ DataNerodeClass.Accepting L hL}
      rules := Set.range mkRule
      rules_finite := Set.finite_range mkRule }
  -- 1. `A` is syntactically deterministic!
  have hAdet : A.IsDeterministic := by
    refine ⟨⟨q₀, rfl, fun _ h => h⟩, ?_⟩
    rintro _ ⟨⟨o₁, s₁, ic₁⟩, rfl⟩ _ ⟨⟨o₂, s₂, ic₂⟩, rfl⟩ hsrc hlab hsat
    dsimp [mkRule] at hsrc hlab hsat ⊢
    subst hsrc; subst hlab
    by_cases hic : ic₁ = ic₂
    · subst hic; exact ⟨rfl, rfl⟩
    · exact absurd hsat (hnot_sat_ne o₁ hic)
  -- 2. Exact single-step characterization from canonical configurations `g • ⟨o, canonRegs o⟩`!
  have hstep_from_canon : ∀ (o : Q_syn) (g : VecF2Aut) (s : S) (x : VecF2),
      ∃ (o' : Q_syn) (g' : VecF2Aut),
        A.Step (g • ⟨o, canonRegs o⟩) (s, x) (g' • ⟨o', canonRegs o'⟩) ∧
        g' • o'.1 = (g • o.1).step (s, x) := by
    intro o g s x
    let x₀ := g⁻¹ • x
    -- Classify `x₀` into `ic : InputCase o` and pick `σ` fixing `clSupp o.1` with `σ • rep = x₀`:
    have hex_ic : ∃ (ic : InputCase o) (σ : VecF2Aut),
        QFFormula.evalPartial vecF2Structure (canonRegs o) x₀ (caseGuard o ic) ∧
        (∀ v ∈ sys.clSupp o.1, σ • v = v) ∧ σ • repInput o ic = x₀ := by
      by_cases hx0 : x₀ = 0
      · refine ⟨.inl (), 1, (heval_canon_iff o x₀ (.inl ())).mpr hx0,
          fun _ _ => one_smul _ _, by simp [repInput, hx0]⟩
      · by_cases hexk : ∃ k : Fin (d o), x₀ = vec o k
        · obtain ⟨k, hk⟩ := hexk
          refine ⟨.inr (.inl k), 1, (heval_canon_iff o x₀ (.inr (.inl k))).mpr hk,
            fun _ _ => one_smul _ _, by simp [repInput, hk]⟩
        · have hnek : ∀ k : Fin (d o), x₀ ≠ vec o k := fun k h => hexk ⟨k, h⟩
          obtain ⟨σ, hσ_fix, hσ_fr⟩ := hex_fresh_fix o hx0 hnek
          exact ⟨.inr (.inr ()), σ,
            (heval_canon_iff o x₀ (.inr (.inr ()))).mpr ⟨hx0, hnek⟩, hσ_fix, hσ_fr⟩
    obtain ⟨ic, σ, heval₀, hσ_fix, hσ_in⟩ := hex_ic
    have hσ_canon : σ • canonRegs o = canonRegs o := funext fun i => by
      change Option.map (σ • ·) (canonRegs o i) = canonRegs o i
      by_cases hi : i.1 < d o
      · simp only [canonRegs, hi, ↓reduceDIte, Option.map_some]
        exact congrArg some (hσ_fix _ (Finset.erase_subset 0 _ (hvec_mem o ⟨i.1, hi⟩)))
      · simp [canonRegs, hi]
    have hσ_o : σ • o.1 = o.1 := sys.clSupp_supports o.1 σ fun {v} hv =>
      hσ_fix v (Finset.mem_coe.mp hv)
    let o' := dstOf o s ic
    let τ := tauOf o s ic
    have hstep₀ : A.Step ⟨o, canonRegs o⟩ (s, x₀) ((σ * τ) • ⟨o', canonRegs o'⟩) := by
      refine ⟨mkRule ⟨o, s, ic⟩, ⟨⟨o, s, ic⟩, rfl⟩, rfl, rfl, rfl, heval₀, ?_⟩
      change (σ * τ) • canonRegs o' =
        LinearTermRA.applyUpd (canonRegs o) (updOf o s ic) x₀
      rw [← hσ_in, ← hσ_canon, LinearTermRA.applyUpd_smul, hupdOf o s ic, mul_smul]
    have hstep_g : A.Step (g • ⟨o, canonRegs o⟩) (s, x) ((g * σ * τ) • ⟨o', canonRegs o'⟩) := by
      have hx : actLetter g (s, x₀) = (s, x) := Prod.ext rfl (smul_inv_smul g x)
      rw [← hx, mul_assoc, mul_smul]
      exact (A.step_aut g).mpr hstep₀
    refine ⟨o', g * σ * τ, hstep_g, ?_⟩
    calc (g * σ * τ) • o'.1
        = g • (σ • (τ • o'.1)) := by simp [mul_smul]
      _ = g • (σ • (o.1.step (s, repInput o ic))) := by rw [htauOf o s ic]
      _ = g • ((σ • o.1).step (s, σ • repInput o ic)) := by
            rw [← DataNerodeClass.step_equivariant]; rfl
      _ = g • (o.1.step (s, x₀)) := by rw [hσ_o, hσ_in]
      _ = (g • o.1).step (s, x) := by
            rw [← DataNerodeClass.step_equivariant]
            change DataNerodeClass.step (g • o.1) (s, g • x₀) = _
            rw [smul_inv_smul]
  -- 3. By induction on `w`, `A` has a unique reachable configuration along `w`, tracking `[w]_L`!
  have hreach_exact : ∀ w : List (S × VecF2),
      ∃ (o : Q_syn) (g : VecF2Aut),
        A.reachable w = {g • ⟨o, canonRegs o⟩} ∧
        g • o.1 = DataNerodeClass.mkClass w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨q₀, 1, ?_, one_smul _ _⟩
      apply Set.eq_singleton_iff_unique_mem.mpr
      have hmem :
          (1 : VecF2Aut) • (⟨q₀, canonRegs q₀⟩ : Config Q_syn VecF2 R) ∈ A.reachable [] := by
        rw [one_smul]
        have hc : (⟨q₀, canonRegs q₀⟩ : Config Q_syn VecF2 R) = Config.init q₀ :=
          Config.ext rfl hcanon_q₀
        rw [hc]
        exact ⟨q₀, rfl, .nil _⟩
      exact ⟨hmem, fun c hc =>
        LinearTermRA.reachable_subsingleton_of_isDeterministic hAdet [] hc hmem⟩
    | append_singleton u p ih =>
      obtain ⟨o, g, hu_eq, hgo⟩ := ih
      obtain ⟨o', g', hstep, hg'o'⟩ := hstep_from_canon o g p.1 p.2
      have hcu : g • (⟨o, canonRegs o⟩ : Config Q_syn VecF2 R) ∈ A.reachable u := by
        rw [hu_eq]; exact rfl
      obtain ⟨qi, hqi, hrun_u⟩ := hcu
      have hmem' : g' • (⟨o', canonRegs o'⟩ : Config Q_syn VecF2 R) ∈ A.reachable (u ++ [p]) :=
        ⟨qi, hqi, LinearTermRA.run_append_iff.mpr
          ⟨_, hrun_u, .cons (by simpa using hstep) (.nil _)⟩⟩
      refine ⟨o', g', Set.eq_singleton_iff_unique_mem.mpr
        ⟨hmem', fun c hc =>
          LinearTermRA.reachable_subsingleton_of_isDeterministic hAdet _ hc hmem'⟩, ?_⟩
      rw [hg'o', hgo]
      exact DataNerodeClass.step_mkClass u p
  -- 4. Conclude `A.language = L`!
  have hAlang : A.language = L := by
    ext w
    obtain ⟨o, g, hreach_w, hgo⟩ := hreach_exact w
    have hmem_A : w ∈ A.language ↔ ∃ c ∈ A.reachable w, c.state ∈ A.accept := by
      change (∃ qi ∈ A.init, ∃ cf, A.Run (Config.init qi) w cf ∧ cf.state ∈ A.accept) ↔
        ∃ c ∈ A.reachable w, c.state ∈ A.accept
      exact ⟨fun ⟨qi, hqi, cf, hr, hacc⟩ => ⟨cf, ⟨qi, hqi, hr⟩, hacc⟩,
        fun ⟨cf, ⟨qi, hqi, hr⟩, hacc⟩ => ⟨qi, hqi, cf, hr, hacc⟩⟩
    rw [hmem_A, hreach_w]
    simp only [Set.mem_singleton_iff, exists_eq_left, Config.smul_state, A]
    change o.1 ∈ DataNerodeClass.Accepting L hL ↔ w ∈ L
    have hacc_eqv : g • o.1 ∈ DataNerodeClass.Accepting L hL ↔
        o.1 ∈ DataNerodeClass.Accepting L hL := by
      conv_lhs => rw [← DataNerodeClass.accepting_equivariant g]
      exact Set.smul_mem_smul_set_iff
    rw [← hacc_eqv, hgo, DataNerodeClass.mkClass_mem_accepting]
  rw [← hAlang]
  exact isLinearTermDRARecognizable_of_finite hR_pos A hAdet

/-! ### Orbit-finite Nerode characterization and
`LinearTermDRA = LinearTermNRA ∩ co-LinearTermNRA` -/

/-- **Myhill–Nerode characterization of `LinearTermDRA` over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** For a finite label set $S$ and an equivariant data language
$L$ over `vecF2Structure`, $L$ is recognized by a deterministic `LinearTermRA` if and only if its
Myhill–Nerode quotient is orbit-finite under $\mathrm{Aut}(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$. -/
theorem linearTermDRA_iff_orbitFinite_nerodeClass_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)} (hL : IsEquivariantLang VecF2Aut L) :
    IsLinearTermDRARecognizable L ↔
      OrbitFinite VecF2Aut VecF2 (Set.univ : Set (DataNerodeClass L hL)) := by
  refine ⟨fun hDRA => ?_, linearTermDRA_of_orbitFinite_nerodeClass_vecF2 hL⟩
  obtain ⟨_, hOF⟩ := orbitFinite_nerodeClass_of_linearTermDRA_vecF2 hDRA
  exact hOF

/-- For a finite label set $S$, the complement of a `LinearTermDRA`-recognizable data language over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ is `LinearTermDRA`-recognizable. -/
theorem IsLinearTermDRARecognizable.compl {S : Type*} [Finite S] {L : Language (S × VecF2)}
    (h : IsLinearTermDRARecognizable L) : IsLinearTermDRARecognizable Lᶜ := by
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_linearTermDRA_vecF2 h
  have hEqv_c : IsEquivariantLang VecF2Aut Lᶜ := by
    rw [isEquivariantLang_iff] at hEqv ⊢
    intro g w; exact not_congr (hEqv g w)
  -- Isomorphism `DataNerodeClass L hEqv ≃ DataNerodeClass Lᶜ hEqv_c`!
  let e : DataNerodeClass L hEqv → DataNerodeClass Lᶜ hEqv_c := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => DataNerodeClass.mkClass (L := Lᶜ) (hL := hEqv_c) v)
      (fun u v huv => DataNerodeClass.ext (Quotient.sound (by
        ext z; exact not_congr ((nerodeRel_iff.mp huv) z))))
      q.toNerode
  have he_eqv : ∀ (g : VecF2Aut) q, e (g • q) = g • e q := by
    rintro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ _ => rfl
  have he_surj : e '' Set.univ = Set.univ := by
    ext ⟨q⟩
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    induction q using Quotient.inductionOn with
    | _ v => exact ⟨DataNerodeClass.mkClass v, rfl⟩
  obtain ⟨M, hM⟩ := (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mp hOF
  have hMc := hM.image he_eqv
  rw [he_surj] at hMc
  exact linearTermDRA_of_orbitFinite_nerodeClass_vecF2 hEqv_c
    ((orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr ⟨M, hMc⟩)

/-- **$\mathrm{LinearTermDRA} = \mathrm{LinearTermNRA} \cap \mathrm{coLinearTermNRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** For a finite label set $S$, a data language $L$ over
`vecF2Structure` is recognized by a deterministic `LinearTermRA` if and only if $L$ and its
complement are both recognized by `LinearTermRA`s with a positive number of registers and finitely
many control states. Klin, Lasota and Toruńczyk (FoSSaCS 2021, §9) conjecture
$\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ for all oligomorphic $\omega$-stable atoms; a
`LinearTermRA` may store $r_j + x$ in a register, whereas a `RegisterAutomaton` stores only input
letters. -/
theorem linearTermDRA_iff_linearTermNra_and_coNra_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)} :
    IsLinearTermDRARecognizable L ↔
      IsLinearTermNRARecognizable L ∧ IsLinearTermNRARecognizable Lᶜ := by
  refine ⟨fun h => ⟨h.toNRA, h.compl.toNRA⟩, fun ⟨hL, hLc⟩ => ?_⟩
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_linearTermNra_and_coNra_vecF2 hL hLc
  exact linearTermDRA_of_orbitFinite_nerodeClass_vecF2 hEqv hOF

/-- **$\mathrm{NRA} \cap \mathrm{coNRA} \subseteq \mathrm{LinearTermDRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** For a finite label set $S$, if a data language $L$ over
`vecF2Structure` and its complement are both NRA-recognizable (`IsNRARecognizable`), then $L$ and
its complement are both recognized by deterministic `LinearTermRA`s. The deterministic automaton may
store $r_j + x$ in a register, whereas a `RegisterAutomaton` stores only input letters. -/
theorem exists_linearTermDRA_of_nra_and_coNra_vecF2 {S : Type*} [Finite S]
    {L : Language (S × VecF2)}
    (hL : IsNRARecognizable vecF2Structure L)
    (hLc : IsNRARecognizable vecF2Structure Lᶜ) :
    IsLinearTermDRARecognizable L ∧ IsLinearTermDRARecognizable Lᶜ := by
  have hDRA := linearTermDRA_iff_linearTermNra_and_coNra_vecF2.mpr
    ⟨hL.toLinearTermNRA, hLc.toLinearTermNRA⟩
  exact ⟨hDRA, hDRA.compl⟩

/-! ### Strict separation of `LinearTermDRA` from store-only `NRA` and failure of relational
homogeneity on `(𝔽₂^(ℕ), +, 0)` -/

section FourSumSeparation

private noncomputable def eVec (k : ℕ) : VecF2 := VecF2.stdBasis k
private noncomputable def s3Vec : VecF2 := eVec 0 + eVec 1 + eVec 2

private theorem s3Vec_apply_0 : s3Vec 0 = 1 := by simp [s3Vec, eVec, VecF2.stdBasis]
private theorem s3Vec_apply_1 : s3Vec 1 = 1 := by simp [s3Vec, eVec, VecF2.stdBasis]
private theorem s3Vec_apply_2 : s3Vec 2 = 1 := by simp [s3Vec, eVec, VecF2.stdBasis]
private theorem s3Vec_apply_3 : s3Vec 3 = 0 := by simp [s3Vec, eVec, VecF2.stdBasis]

private theorem isBasis3_mem {v : VecF2}
    (hv : v = eVec 0 ∨ v = eVec 1 ∨ v = eVec 2) :
    v ≠ 0 ∧ v ≠ s3Vec ∧ v ≠ eVec 3 ∧ v 3 = 0 := by
  rcases hv with rfl | rfl | rfl
  · refine ⟨fun h => by have := congrArg (· 0) h; simp [eVec, VecF2.stdBasis] at this,
      fun h => by have := congrArg (· 1) h; simp [s3Vec_apply_1, eVec, VecF2.stdBasis] at this,
      fun h => by have := congrArg (· 3) h; simp [eVec, VecF2.stdBasis] at this,
      by simp [eVec, VecF2.stdBasis]⟩
  · refine ⟨fun h => by have := congrArg (· 1) h; simp [eVec, VecF2.stdBasis] at this,
      fun h => by have := congrArg (· 0) h; simp [s3Vec_apply_0, eVec, VecF2.stdBasis] at this,
      fun h => by have := congrArg (· 3) h; simp [eVec, VecF2.stdBasis] at this,
      by simp [eVec, VecF2.stdBasis]⟩
  · refine ⟨fun h => by have := congrArg (· 2) h; simp [eVec, VecF2.stdBasis] at this,
      fun h => by have := congrArg (· 0) h; simp [s3Vec_apply_0, eVec, VecF2.stdBasis] at this,
      fun h => by have := congrArg (· 3) h; simp [eVec, VecF2.stdBasis] at this,
      by simp [eVec, VecF2.stdBasis]⟩

private theorem sum_two_basis3_ne {u v : VecF2}
    (hu : u = eVec 0 ∨ u = eVec 1 ∨ u = eVec 2)
    (hv : v = eVec 0 ∨ v = eVec 1 ∨ v = eVec 2) :
    u + v ≠ s3Vec ∧ u + v ≠ eVec 3 := by
  refine ⟨?_, fun h => by
    have h3 := congrArg (· 3) h
    simp only [Finsupp.add_apply, (isBasis3_mem hu).2.2.2, (isBasis3_mem hv).2.2.2] at h3
    simp [eVec, VecF2.stdBasis] at h3⟩
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · intro h; have := congrArg (· 2) h; simp [s3Vec_apply_2, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 2) h; simp [s3Vec_apply_2, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 1) h; simp [s3Vec_apply_1, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 2) h; simp [s3Vec_apply_2, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 0) h; simp [s3Vec_apply_0, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 0) h; simp [s3Vec_apply_0, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 1) h; simp [s3Vec_apply_1, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 0) h; simp [s3Vec_apply_0, eVec, VecF2.stdBasis] at this
  · intro h; have := congrArg (· 0) h; simp [s3Vec_apply_0, eVec, VecF2.stdBasis] at this

private theorem s3Vec_ne_zero : s3Vec ≠ 0 := fun h => by
  have := congrArg (· 0) h; simp [s3Vec_apply_0] at this

private theorem e3Vec_ne_zero : eVec 3 ≠ 0 := fun h => by
  have := congrArg (· 3) h; simp [eVec, VecF2.stdBasis] at this

/-- **`vecF2Structure` is not homogeneous.** Some partial isomorphism of
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$ defined on a finite set does not extend to an automorphism
(`¬ Homogeneous vecF2Structure`). -/
theorem not_homogeneous_vecF2Structure : ¬ Homogeneous vecF2Structure := by
  intro hHom
  let u : Fin 4 → VecF2 := ![eVec 0, eVec 1, eVec 2, s3Vec]
  let v : Fin 4 → VecF2 := ![eVec 0, eVec 1, eVec 2, eVec 3]
  have hlow : ∀ i : Fin 4, i ≠ 3 →
      u i = v i ∧ (u i = eVec 0 ∨ u i = eVec 1 ∨ u i = eVec 2) := by
    intro i hi
    fin_cases i
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · exact absurd rfl hi
  have hdiag : SameDiagram vecF2Structure u v := by
    refine ⟨fun i j => ?_, fun k R args => ?_⟩
    · by_cases hi : i = 3 <;> by_cases hj : j = 3
      · subst hi; subst hj; simp
      · subst hi
        obtain ⟨huj, hbj⟩ := hlow j hj
        exact ⟨fun h => absurd h.symm (isBasis3_mem hbj).2.1,
          fun h => absurd (huj.trans h.symm) (isBasis3_mem hbj).2.2.1⟩
      · subst hj
        obtain ⟨hui, hbi⟩ := hlow i hi
        exact ⟨fun h => absurd h (isBasis3_mem hbi).2.1,
          fun h => absurd (hui.trans h) (isBasis3_mem hbi).2.2.1⟩
      · rw [(hlow i hi).1, (hlow j hj).1]
    · cases R with
      | zero =>
        change u (args 0) = 0 ↔ v (args 0) = 0
        by_cases h0 : args 0 = 3
        · rw [h0]; exact ⟨fun h => absurd h s3Vec_ne_zero, fun h => absurd h e3Vec_ne_zero⟩
        · rw [(hlow _ h0).1]
      | add =>
        change u (args 0) + u (args 1) = u (args 2) ↔ v (args 0) + v (args 1) = v (args 2)
        by_cases h0 : args 0 = 3 <;> by_cases h1 : args 1 = 3 <;> by_cases h2 : args 2 = 3
        · simp [h0, h1, h2, u, v, VecF2.add_self_vec, s3Vec_ne_zero.symm, e3Vec_ne_zero.symm]
        · obtain ⟨heq2, hb2⟩ := hlow _ h2
          simp [h0, h1, u, v, VecF2.add_self_vec, ← heq2, (isBasis3_mem hb2).1.symm]
        · obtain ⟨heq1, hb1⟩ := hlow _ h1
          have hL : ¬ (s3Vec + u (args 1) = s3Vec) := fun h => by
            have := congrArg (s3Vec + ·) h
            rw [VecF2.add_cancel_left, VecF2.add_self_vec] at this
            exact (isBasis3_mem hb1).1 this
          have hR : ¬ (eVec 3 + v (args 1) = eVec 3) := fun h => by
            have := congrArg (eVec 3 + ·) h
            rw [VecF2.add_cancel_left, VecF2.add_self_vec, ← heq1] at this
            exact (isBasis3_mem hb1).1 this
          simp [h0, h2, u, v, hL, hR]
        · obtain ⟨heq1, hb1⟩ := hlow _ h1
          obtain ⟨heq2, hb2⟩ := hlow _ h2
          have hL : ¬ (s3Vec + u (args 1) = u (args 2)) := fun h => by
            have h' : (s3Vec + u (args 1)) + u (args 1) = u (args 2) + u (args 1) :=
              congrArg (· + u (args 1)) h
            rw [VecF2.add_cancel_right, add_comm] at h'
            exact (sum_two_basis3_ne hb1 hb2).1 h'.symm
          have hR : ¬ (eVec 3 + v (args 1) = v (args 2)) := fun h => by
            have h' : (eVec 3 + v (args 1)) + v (args 1) = v (args 2) + v (args 1) :=
              congrArg (· + v (args 1)) h
            rw [VecF2.add_cancel_right, ← heq1, ← heq2, add_comm] at h'
            exact (sum_two_basis3_ne hb1 hb2).2 h'.symm
          simp [h0, u, v, hL, hR]
        · obtain ⟨heq0, hb0⟩ := hlow _ h0
          have hL : ¬ (u (args 0) + s3Vec = s3Vec) := fun h => by
            have h' : (u (args 0) + s3Vec) + s3Vec = s3Vec + s3Vec := congrArg (· + s3Vec) h
            rw [VecF2.add_cancel_right, VecF2.add_self_vec] at h'
            exact (isBasis3_mem hb0).1 h'
          have hR : ¬ (v (args 0) + eVec 3 = eVec 3) := fun h => by
            have h' : (v (args 0) + eVec 3) + eVec 3 = eVec 3 + eVec 3 := congrArg (· + eVec 3) h
            rw [VecF2.add_cancel_right, VecF2.add_self_vec, ← heq0] at h'
            exact (isBasis3_mem hb0).1 h'
          simp [h1, h2, u, v, hL, hR]
        · obtain ⟨heq0, hb0⟩ := hlow _ h0
          obtain ⟨heq2, hb2⟩ := hlow _ h2
          have hL : ¬ (u (args 0) + s3Vec = u (args 2)) := fun h => by
            have h' : u (args 0) + (u (args 0) + s3Vec) = u (args 0) + u (args 2) :=
              congrArg (u (args 0) + ·) h
            rw [VecF2.add_cancel_left] at h'
            exact (sum_two_basis3_ne hb0 hb2).1 h'.symm
          have hR : ¬ (v (args 0) + eVec 3 = v (args 2)) := fun h => by
            have h' : v (args 0) + (v (args 0) + eVec 3) = v (args 0) + v (args 2) :=
              congrArg (v (args 0) + ·) h
            rw [VecF2.add_cancel_left, ← heq0, ← heq2] at h'
            exact (sum_two_basis3_ne hb0 hb2).2 h'.symm
          simp [h1, u, v, hL, hR]
        · obtain ⟨heq0, hb0⟩ := hlow _ h0
          obtain ⟨heq1, hb1⟩ := hlow _ h1
          rw [h2]
          exact ⟨fun h => absurd h (sum_two_basis3_ne hb0 hb1).1,
            fun h => absurd (heq0.symm ▸ heq1.symm ▸ h) (sum_two_basis3_ne hb0 hb1).2⟩
        · rw [(hlow _ h0).1, (hlow _ h1).1, (hlow _ h2).1]
  obtain ⟨π, hπ⟩ := hHom.exists_relAut_of_sameDiagram hdiag
  have h0 : π • eVec 0 = eVec 0 := congrFun hπ 0
  have h1 : π • eVec 1 = eVec 1 := congrFun hπ 1
  have h2 : π • eVec 2 = eVec 2 := congrFun hπ 2
  have h3 : π • s3Vec = eVec 3 := congrFun hπ 3
  have hlin : π • s3Vec = s3Vec := by
    change π • (eVec 0 + eVec 1 + eVec 2) = eVec 0 + eVec 1 + eVec 2
    rw [VecF2.aut_add, VecF2.aut_add, h0, h1, h2]
  have hbad : s3Vec = eVec 3 := hlin.symm.trans h3
  have hc := congrArg (· 3) hbad
  simp [s3Vec_apply_3, eVec, VecF2.stdBasis] at hc

/-- The data language over `Unit × VecF2` of the words of length $4$ whose input vectors
$v_1, v_2, v_3, v_4$ satisfy $v_1 + v_2 + v_3 + v_4 = 0$. -/
def fourSumZeroLang : Language (Unit × VecF2) :=
  {w | ∃ v₁ v₂ v₃ v₄ : VecF2,
    w = [((), v₁), ((), v₂), ((), v₃), ((), v₄)] ∧ v₁ + v₂ + v₃ + v₄ = 0}

/-- Deterministic 1-register `LinearTermRA` recognizing `fourSumZeroLang`. -/
def fourSumZeroDRA : LinearTermRA Unit (Fin 6) 1 where
  init := {0}
  accept := {4}
  rules :=
    { ⟨0, (), .top, fun _ => .input, 1⟩,
      ⟨1, (), .top, fun _ => .addInput 0, 2⟩,
      ⟨2, (), .top, fun _ => .addInput 0, 3⟩,
      ⟨3, (), .eq none (some 0), fun _ => .clear, 4⟩,
      ⟨3, (), .neg (.eq none (some 0)), fun _ => .clear, 5⟩,
      ⟨4, (), .top, fun _ => .clear, 5⟩,
      ⟨5, (), .top, fun _ => .clear, 5⟩ }
  rules_finite := by simp

theorem fourSumZeroDRA_isDeterministic : fourSumZeroDRA.IsDeterministic := by
  refine ⟨⟨0, rfl, fun _ h => h⟩, ?_⟩
  rintro t₁ ht₁ t₂ ht₂ hsrc _ ⟨reg, x, hg₁, hg₂⟩
  rcases ht₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ht₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact absurd hg₁ hg₂
    | exact absurd hg₂ hg₁
    | exact absurd hsrc (by decide)

theorem fourSumZeroDRA_language : fourSumZeroDRA.language = fourSumZeroLang := by
  ext w
  change (∃ q₀ ∈ fourSumZeroDRA.init, ∃ cf,
    fourSumZeroDRA.Run (Config.init q₀) w cf ∧ cf.state ∈ fourSumZeroDRA.accept) ↔
    w ∈ fourSumZeroLang
  constructor
  · rintro ⟨q₀, hq₀, cf, hr, hacc⟩
    rw [show q₀ = (0 : Fin 6) from hq₀] at hr
    have hacc4 : cf.state = 4 := hacc
    -- Unroll up to 5 steps from `(0, none)`:
    have hstep_from : ∀ {s : Fin 6} {rg : Fin 1 → Option VecF2} {p : Unit × VecF2}
        {c' : Config (Fin 6) VecF2 1},
        fourSumZeroDRA.Step ⟨s, rg⟩ p c' →
        match s with
        | 0 => c' = ⟨1, fun _ => some p.2⟩
        | 1 => c' = ⟨2, fun _ => (rg 0).map (· + p.2)⟩
        | 2 => c' = ⟨3, fun _ => (rg 0).map (· + p.2)⟩
        | 3 => (rg 0 = some p.2 ∧ c' = ⟨4, fun _ => none⟩) ∨ c'.state = 5
        | 4 => c'.state = 5
        | 5 => c'.state = 5 := by
      intro s rg p c' ⟨t, ht, hsrc, _, hdst, hg, hregs⟩
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst hsrc
      · exact Config.ext hdst.symm hregs
      · exact Config.ext hdst.symm (hregs.trans (funext fun i => by fin_cases i; rfl))
      · exact Config.ext hdst.symm (hregs.trans (funext fun i => by fin_cases i; rfl))
      · left
        have hdef : (rg 0).isSome := hg.1 0 (by
          simp [QFFormula.usedRegs])
        obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hdef
        have htot : p.2 = (rg 0).getD p.2 := hg.2
        rw [hval] at htot
        exact ⟨hval.trans (congrArg some htot.symm), Config.ext hdst.symm hregs⟩
      · right; exact hdst.symm
      · exact hdst.symm
      · exact hdst.symm
    have hno_5 : ∀ {rg : Fin 1 → Option VecF2} {u : List (Unit × VecF2)}
        {c' : Config (Fin 6) VecF2 1},
        fourSumZeroDRA.Run ⟨5, rg⟩ u c' → c'.state = 5 := by
      intro rg u c' hrun
      induction u generalizing rg with
      | nil => cases hrun; rfl
      | cons p u ih =>
        cases hrun with
        | @cons _ cm _ _ _ hs hrest =>
          have hcm : cm = ⟨5, cm.regs⟩ := Config.ext (hstep_from hs) rfl
          rw [hcm] at hrest
          exact ih hrest
    rcases w with _ | ⟨⟨⟨⟩, v₁⟩, _ | ⟨⟨⟨⟩, v₂⟩, _ | ⟨⟨⟨⟩, v₃⟩, _ | ⟨⟨⟨⟩, v₄⟩, wrest⟩⟩⟩⟩
    · cases hr; cases hacc4
    · cases hr with
      | cons hs1 hr1 =>
        rw [hstep_from hs1] at hr1; cases hr1; cases hacc4
    · cases hr with
      | cons hs1 hr1 =>
        rw [hstep_from hs1] at hr1
        cases hr1 with
        | cons hs2 hr2 =>
          rw [hstep_from hs2] at hr2; cases hr2; cases hacc4
    · cases hr with
      | cons hs1 hr1 =>
        rw [hstep_from hs1] at hr1
        cases hr1 with
        | cons hs2 hr2 =>
          rw [hstep_from hs2] at hr2
          cases hr2 with
          | cons hs3 hr3 =>
            rw [hstep_from hs3] at hr3; cases hr3; cases hacc4
    · cases hr with
      | cons hs1 hr1 =>
        rw [hstep_from hs1] at hr1
        cases hr1 with
        | cons hs2 hr2 =>
          rw [hstep_from hs2] at hr2
          cases hr2 with
          | cons hs3 hr3 =>
            rw [hstep_from hs3] at hr3
            cases hr3 with
            | @cons _ c4 _ _ _ hs4 hr4 =>
              rcases hstep_from hs4 with ⟨hEq, hc4⟩ | hc4_5
              · simp only [Option.map_some, Option.some.injEq] at hEq
                cases wrest with
                | nil =>
                  refine ⟨v₁, v₂, v₃, v₄, rfl, ?_⟩
                  rw [← hEq, VecF2.add_self_vec]
                | cons p5 wrest' =>
                  rw [hc4] at hr4
                  cases hr4 with
                  | @cons _ c5 _ _ _ hs5 hr5 =>
                    have hc5 : c5 = ⟨5, c5.regs⟩ := Config.ext (hstep_from hs5) rfl
                    rw [hc5] at hr5
                    have h5 := hno_5 hr5
                    rw [h5] at hacc4; cases hacc4
              · have hc4' : c4 = ⟨5, c4.regs⟩ := Config.ext hc4_5 rfl
                rw [hc4'] at hr4
                have h5 := hno_5 hr4
                rw [h5] at hacc4; cases hacc4
  · rintro ⟨v₁, v₂, v₃, v₄, rfl, hsum⟩
    have hv4 : v₄ = v₁ + v₂ + v₃ := by
      have h1 : (v₁ + v₂ + v₃) + (v₁ + v₂ + v₃ + v₄) = (v₁ + v₂ + v₃) + 0 :=
        congrArg ((v₁ + v₂ + v₃) + ·) hsum
      rw [add_zero, VecF2.add_cancel_left] at h1
      exact h1
    refine ⟨0, rfl, ⟨4, fun _ => none⟩, ?_, rfl⟩
    have htop_ev : ∀ (rg : Fin 1 → Option VecF2) (v : VecF2),
        QFFormula.evalPartial vecF2Structure rg v .top :=
      fun _ _ => ⟨fun _ h => absurd h (Finset.notMem_empty _), trivial⟩
    have hs1 : fourSumZeroDRA.Step (Config.init 0) ((), v₁) ⟨1, fun _ => some v₁⟩ :=
      ⟨⟨0, (), .top, fun _ => .input, 1⟩, by simp [fourSumZeroDRA], rfl, rfl, rfl,
        htop_ev _ _, rfl⟩
    have hs2 : fourSumZeroDRA.Step ⟨1, fun _ => some v₁⟩ ((), v₂) ⟨2, fun _ => some (v₁ + v₂)⟩ :=
      ⟨⟨1, (), .top, fun _ => .addInput 0, 2⟩, by simp [fourSumZeroDRA], rfl, rfl, rfl,
        htop_ev _ _, rfl⟩
    have hs3 : fourSumZeroDRA.Step ⟨2, fun _ => some (v₁ + v₂)⟩ ((), v₃)
        ⟨3, fun _ => some (v₁ + v₂ + v₃)⟩ :=
      ⟨⟨2, (), .top, fun _ => .addInput 0, 3⟩, by simp [fourSumZeroDRA], rfl, rfl, rfl,
        htop_ev _ _, rfl⟩
    have hs4 : fourSumZeroDRA.Step ⟨3, fun _ => some (v₁ + v₂ + v₃)⟩ ((), v₄)
        ⟨4, fun _ => none⟩ :=
      ⟨⟨3, (), .eq none (some 0), fun _ => .clear, 4⟩, by simp [fourSumZeroDRA], rfl, rfl, rfl,
        ⟨fun _ _ => rfl, hv4⟩, rfl⟩
    exact .cons hs1 (.cons hs2 (.cons hs3 (.cons hs4 (.nil _))))

/-- `fourSumZeroLang` is recognized by a deterministic `LinearTermRA`
(`IsLinearTermDRARecognizable`). -/
theorem isLinearTermDRARecognizable_fourSumZeroLang :
    IsLinearTermDRARecognizable fourSumZeroLang := by
  rw [← fourSumZeroDRA_language]
  exact isLinearTermDRARecognizable_of_finite (by decide)
    fourSumZeroDRA fourSumZeroDRA_isDeterministic

/-- `fourSumZeroLang` is not recognized by any register automaton over `vecF2Structure` with a
positive number of registers and finitely many control states
(`¬ IsNRARecognizable vecF2Structure fourSumZeroLang`). -/
theorem not_isNRARecognizable_fourSumZeroLang :
    ¬ IsNRARecognizable vecF2Structure fourSumZeroLang := by
  rintro ⟨r, _, Q, _, A, hAL⟩
  let u3 : List (Unit × VecF2) := [((), eVec 0), ((), eVec 1), ((), eVec 2)]
  have hw_good : u3 ++ [((), s3Vec)] ∈ A.language := by
    rw [hAL]
    exact ⟨eVec 0, eVec 1, eVec 2, s3Vec, rfl, VecF2.add_self_vec s3Vec⟩
  rw [RegisterAutomaton.mem_language_iff] at hw_good
  obtain ⟨q₀, hq₀, cf, hrun4, hacc⟩ := hw_good
  obtain ⟨c₃, hrun3, hlast⟩ := RegisterAutomaton.run_append_iff.mp hrun4
  cases hlast with
  | cons hstep4 hnil4 =>
    cases hnil4
    -- Every atom in `c₃.regs` came from `u3`, so lies in `{eVec 0, eVec 1, eVec 2}`!
    have hatoms_sub : ∀ {c₀ c₁ : Config Q VecF2 r} {v : List (Unit × VecF2)},
        A.Run c₀ v c₁ →
        (∀ i, ∀ a, c₀.regs i = some a → a = eVec 0 ∨ a = eVec 1 ∨ a = eVec 2) →
        (∀ p ∈ v, p.2 = eVec 0 ∨ p.2 = eVec 1 ∨ p.2 = eVec 2) →
        ∀ i, ∀ a, c₁.regs i = some a → a = eVec 0 ∨ a = eVec 1 ∨ a = eVec 2 := by
      intro c₀ c₁ v hr
      induction hr with
      | nil _ => intro h0 _; exact h0
      | @cons c₀ cm c₁ p v hs _ ih =>
        intro h0 hv
        refine ih (fun i a hmi => ?_) (fun q hq => hv q (List.mem_cons_of_mem _ hq))
        obtain ⟨t, -, -, -, -, -, hregs⟩ := hs
        rw [hregs] at hmi
        cases hst : t.store with
        | none => exact h0 i a (by simpa [Config.update, hst] using hmi)
        | some j =>
          rw [hst] at hmi
          by_cases hij : i = j
          · subst hij
            simp only [Config.update, Function.update_self, Option.some.injEq] at hmi
            exact hmi ▸ hv p List.mem_cons_self
          · simp only [Config.update, Function.update_of_ne hij] at hmi
            exact h0 i a hmi
    have hc₃_basis : ∀ i, ∀ a, c₃.regs i = some a → a = eVec 0 ∨ a = eVec 1 ∨ a = eVec 2 :=
      hatoms_sub hrun3 (fun _ _ h => nomatch h) (by
        intro p hp
        simp only [u3, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl))
    -- Indistinguishability of `s3Vec` and `eVec 3` under any `QFFormula VecF2Sig r` over `c₃.regs`!
    have heval_iff : ∀ φ : QFFormula VecF2Sig r,
        (∀ i ∈ φ.usedRegs, (c₃.regs i).isSome) →
        (QFFormula.evalTotal vecF2Structure (fun i => (c₃.regs i).getD s3Vec) s3Vec φ ↔
          QFFormula.evalTotal vecF2Structure (fun i => (c₃.regs i).getD (eVec 3)) (eVec 3) φ) := by
      intro φ
      induction φ with
      | top => intro _; rfl
      | bot => intro _; rfl
      | neg ψ ih => intro hd; exact not_congr (ih hd)
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        intro hd
        exact and_congr
          (ih₁ fun i hi => hd i (Finset.mem_union_left _ hi))
          (ih₂ fun i hi => hd i (Finset.mem_union_right _ hi))
      | or ψ₁ ψ₂ ih₁ ih₂ =>
        intro hd
        exact or_congr
          (ih₁ fun i hi => hd i (Finset.mem_union_left _ hi))
          (ih₂ fun i hi => hd i (Finset.mem_union_right _ hi))
      | eq v₁ v₂ =>
        intro hd
        have hvar : ∀ v : Option (Fin r),
            v.toFinset ⊆ (QFFormula.eq (Sig := VecF2Sig) v₁ v₂).usedRegs →
            (v = none ∨ ∃ i, v = some i ∧ ∃ a, c₃.regs i = some a ∧
              (a = eVec 0 ∨ a = eVec 1 ∨ a = eVec 2)) := by
          intro v hv
          cases v with
          | none => exact Or.inl rfl
          | some i =>
            have his : (c₃.regs i).isSome := hd i (hv (by simp))
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp his
            exact Or.inr ⟨i, rfl, a, ha, hc₃_basis i a ha⟩
        rcases hvar v₁ Finset.subset_union_left with rfl | ⟨i₁, rfl, a₁, ha₁, hb₁⟩ <;>
          rcases hvar v₂ Finset.subset_union_right with rfl | ⟨i₂, rfl, a₂, ha₂, hb₂⟩
        · simp [QFFormula.evalTotal, QFFormula.evalVar]
        · simp only [QFFormula.evalTotal, QFFormula.evalVar, ha₂, Option.getD_some]
          exact ⟨fun h => absurd h.symm (isBasis3_mem hb₂).2.1,
            fun h => absurd h.symm (isBasis3_mem hb₂).2.2.1⟩
        · simp only [QFFormula.evalTotal, QFFormula.evalVar, ha₁, Option.getD_some]
          exact ⟨fun h => absurd h (isBasis3_mem hb₁).2.1,
            fun h => absurd h (isBasis3_mem hb₁).2.2.1⟩
        · simp [QFFormula.evalTotal, QFFormula.evalVar, ha₁, ha₂]
      | rel R args =>
        intro hd
        have harg : ∀ m, args m = none ∨ ∃ i, args m = some i ∧ ∃ a, c₃.regs i = some a ∧
            (a = eVec 0 ∨ a = eVec 1 ∨ a = eVec 2) := by
          intro m
          cases hm : args m with
          | none => exact Or.inl rfl
          | some i =>
            have his : (c₃.regs i).isSome := hd i (Finset.mem_biUnion.mpr
              ⟨m, Finset.mem_univ m, by simp [hm]⟩)
            obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp his
            exact Or.inr ⟨i, rfl, a, ha, hc₃_basis i a ha⟩
        cases R with
        | zero =>
          rcases harg 0 with h0 | ⟨i, h0, a, ha, hb⟩
          · simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0,
              s3Vec_ne_zero, e3Vec_ne_zero]
          · simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, ha]
        | add =>
          rcases harg 0 with h0 | ⟨i₀, h0, a₀, ha₀, hb₀⟩ <;>
            rcases harg 1 with h1 | ⟨i₁, h1, a₁, ha₁, hb₁⟩ <;>
            rcases harg 2 with h2 | ⟨i₂, h2, a₂, ha₂, hb₂⟩
          · simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2,
              VecF2.add_self_vec, s3Vec_ne_zero.symm, e3Vec_ne_zero.symm]
          · simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2, ha₂,
              VecF2.add_self_vec, (isBasis3_mem hb₂).1.symm]
          · have hL : ¬ (s3Vec + a₁ = s3Vec) := fun h => by
              have h' : s3Vec + (s3Vec + a₁) = s3Vec + s3Vec := congrArg (s3Vec + ·) h
              rw [VecF2.add_cancel_left, VecF2.add_self_vec] at h'
              exact (isBasis3_mem hb₁).1 h'
            have hR : ¬ (eVec 3 + a₁ = eVec 3) := fun h => by
              have h' : eVec 3 + (eVec 3 + a₁) = eVec 3 + eVec 3 := congrArg (eVec 3 + ·) h
              rw [VecF2.add_cancel_left, VecF2.add_self_vec] at h'
              exact (isBasis3_mem hb₁).1 h'
            simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2, ha₁, hL, hR]
          · have hL : ¬ (s3Vec + a₁ = a₂) := fun h => by
              have h' : (s3Vec + a₁) + a₁ = a₂ + a₁ := congrArg (· + a₁) h
              rw [VecF2.add_cancel_right, add_comm] at h'
              exact (sum_two_basis3_ne hb₁ hb₂).1 h'.symm
            have hR : ¬ (eVec 3 + a₁ = a₂) := fun h => by
              have h' : (eVec 3 + a₁) + a₁ = a₂ + a₁ := congrArg (· + a₁) h
              rw [VecF2.add_cancel_right, add_comm] at h'
              exact (sum_two_basis3_ne hb₁ hb₂).2 h'.symm
            simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2,
              ha₁, ha₂, hL, hR]
          · have hL : ¬ (a₀ + s3Vec = s3Vec) := fun h => by
              have h' : (a₀ + s3Vec) + s3Vec = s3Vec + s3Vec := congrArg (· + s3Vec) h
              rw [VecF2.add_cancel_right, VecF2.add_self_vec] at h'
              exact (isBasis3_mem hb₀).1 h'
            have hR : ¬ (a₀ + eVec 3 = eVec 3) := fun h => by
              have h' : (a₀ + eVec 3) + eVec 3 = eVec 3 + eVec 3 := congrArg (· + eVec 3) h
              rw [VecF2.add_cancel_right, VecF2.add_self_vec] at h'
              exact (isBasis3_mem hb₀).1 h'
            simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2, ha₀, hL, hR]
          · have hL : ¬ (a₀ + s3Vec = a₂) := fun h => by
              have h' : a₀ + (a₀ + s3Vec) = a₀ + a₂ := congrArg (a₀ + ·) h
              rw [VecF2.add_cancel_left] at h'
              exact (sum_two_basis3_ne hb₀ hb₂).1 h'.symm
            have hR : ¬ (a₀ + eVec 3 = a₂) := fun h => by
              have h' : a₀ + (a₀ + eVec 3) = a₀ + a₂ := congrArg (a₀ + ·) h
              rw [VecF2.add_cancel_left] at h'
              exact (sum_two_basis3_ne hb₀ hb₂).2 h'.symm
            simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2,
              ha₀, ha₂, hL, hR]
          · simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2, ha₀, ha₁,
              (sum_two_basis3_ne hb₀ hb₁).1, (sum_two_basis3_ne hb₀ hb₁).2]
          · simp [QFFormula.evalTotal, QFFormula.evalVar, vecF2Structure, h0, h1, h2, ha₀, ha₁, ha₂]
    -- Fire the exact same 4th-step transition `t` on `((), eVec 3)`!
    obtain ⟨t, ht, hsrc, hlab, hdst, hg_s3, _⟩ := hstep4
    have hg_e3 : QFFormula.evalPartial vecF2Structure c₃.regs (eVec 3) t.guard :=
      ⟨hg_s3.1, (heval_iff t.guard hg_s3.1).mp hg_s3.2⟩
    let cf' : Config Q VecF2 r := ⟨t.dst, Config.update c₃.regs t.store (eVec 3)⟩
    have hstep4' : A.Step c₃ ((), eVec 3) cf' := ⟨t, ht, hsrc, hlab, rfl, hg_e3, rfl⟩
    have hrun4' : A.Run (Config.init q₀) (u3 ++ [((), eVec 3)]) cf' :=
      RegisterAutomaton.run_append_iff.mpr ⟨c₃, hrun3, .cons hstep4' (.nil _)⟩
    have hw_bad : u3 ++ [((), eVec 3)] ∈ fourSumZeroLang := by
      rw [← hAL, RegisterAutomaton.mem_language_iff]
      exact ⟨q₀, hq₀, cf', hrun4', show t.dst ∈ A.accept from hdst.symm ▸ hacc⟩
    obtain ⟨v₁, v₂, v₃, v₄, hEq_w, hsum0⟩ := hw_bad
    simp only [u3, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
      and_true] at hEq_w
    rcases hEq_w with ⟨rfl, rfl, rfl, rfl⟩
    have hc3 := congrArg (· 3) hsum0
    simp [eVec, VecF2.stdBasis] at hc3

end FourSumSeparation

end Cslib.Automata.Register
