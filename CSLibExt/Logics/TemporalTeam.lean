/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.KripkeStructure
public import CSLibExt.Logics.LTL.OmegaWord

/-!
# Temporal team logics with time evaluation functions

Syntax, stuttering time-evaluation-function semantics, and finite Kripke model checking for
TeamLTL, TeamCTL, TeamCTL*, their existential and universal fragments, and their extensions with
Boolean disjunction.

Traces are infinite sequences of atom sets (`Cslib.ωSequence (Set Atom)`). A team is a possibly
infinite multiset of traces, represented as an indexed family `Occ → Trace Atom` so that distinct
occurrences may carry the same trace; `Satisfies.iff_of_equiv` proves that satisfaction depends
only on the multiset up to bijection of occurrence indices.

A candidate time evaluation function (clock) `τ : ℕ → Occ → ℕ` assigns each trace occurrence a
local position at each global step. Stuttering tefs are monotone and stepwise; tefs are moreover
strictly monotone (at every global step, at least one occurrence advances). Semantics is evaluated
on `(T, τ, i)` so that splitting a team under disjunction preserves stuttering clocks, while the
quantifiers `∃` and `∀` range over strictly monotone tefs agreeing with `τ` up to time `i`.
Model checking restricts to finite rooted serial Kripke structures (`RootedKripkeStructure`),
matching the source's rooted Kripke structures.

## References

* [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
  (§§2, 3.1–3.3, 3.5)][gutsfeld2024temporalteamv3].
-/

@[expose] public section

namespace Cslib.TemporalTeam

universe u v w

/-! ### Traces, teams, and time evaluation functions -/

/-- **Trace over atomic propositions.** An infinite sequence $t \in (2^{\mathsf{AP}})^\omega$ of
sets of atomic propositions, represented as a `Cslib.ωSequence (Set Atom)`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2)][gutsfeld2024temporalteamv3]. -/
abbrev Trace (Atom : Type u) := ωSequence (Set Atom)

/-- **Team (multiset of traces).** A possibly infinite multiset of traces over `Atom`, encoded as
an indexed family `Occ → Trace Atom`. Distinct indices in `Occ` may carry equal traces, preserving
multiplicities, and `Occ` may be empty, finite, or infinite.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.1)][gutsfeld2024temporalteamv3]. -/
abbrev Team (Atom : Type u) (Occ : Type v) := Occ → Trace Atom

/-- **Team restriction.** Restrict a team `T` to the occurrences lying in `S : Set Occ`, keeping
the trace associated with each occurrence in `S`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1; §3.2)][gutsfeld2024temporalteamv3]. -/
def Team.restrict {Atom : Type u} {Occ : Type v} (T : Team Atom Occ) (S : Set Occ) :
    Team Atom S :=
  fun o => T o.1

/-- **Disjoint union of teams.** The multiset disjoint union $T_1 \uplus T_2$ of two teams,
indexed by the disjoint sum `Occ₁ ⊕ Occ₂` of their occurrence types.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2)][gutsfeld2024temporalteamv3]. -/
def Team.disjUnion {Atom : Type u} {Occ₁ : Type v} {Occ₂ : Type w}
    (T₁ : Team Atom Occ₁) (T₂ : Team Atom Occ₂) : Team Atom (Occ₁ ⊕ Occ₂) :=
  Sum.elim T₁ T₂

/-- **Clock (candidate time evaluation function).** A function $\tau : \mathbb{N} \times T \to
\mathbb{N}$ giving, for each global time step `i : ℕ` and each occurrence `o : Occ`, the local
position `τ i o` of trace `o` at global time `i`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1)][gutsfeld2024temporalteamv3]. -/
abbrev Clock (Occ : Type v) := ℕ → Occ → ℕ

namespace Clock

variable {Occ : Type v}

/-- **Monotone clock.** Every occurrence's local position is nondecreasing at each global step:
$\tau(i, o) \le \tau(i + 1, o)$ for all $i$ and $o$.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Table 1)][gutsfeld2024temporalteamv3]. -/
def IsMonotone (τ : Clock Occ) : Prop :=
  ∀ i o, τ i o ≤ τ (i + 1) o

/-- **Stepwise clock.** Every occurrence's local position increases by at most one per global step:
$\tau(i + 1, o) \le \tau(i, o) + 1$ for all $i$ and $o$. Table 1 of the source writes the combined
bound $\tau(i) \le \tau(i + 1) \le \tau(i) + \vec{1}$; here monotonicity is factored into
`IsMonotone`, so `IsStutteringTef` and `IsTef` enforce the exact combined condition.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Table 1 and Definition 3.1)][gutsfeld2024temporalteamv3]. -/
def IsStepwise (τ : Clock Occ) : Prop :=
  ∀ i o, τ (i + 1) o ≤ τ i o + 1

/-- **Strictly monotone clock.** Monotone, and at every global step at least one occurrence
strictly advances: $\exists o,\; \tau(i, o) < \tau(i + 1, o)$. On an empty occurrence type this
predicate is false.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.1, Table 1)][gutsfeld2024temporalteamv3]. -/
def IsStrictlyMonotone (τ : Clock Occ) : Prop :=
  τ.IsMonotone ∧ ∀ i, ∃ o, τ i o < τ (i + 1) o

/-- **Stuttering time evaluation function (stuttering tef).** A clock that is monotone and
stepwise: every local clock advances by $0$ or $1$ at each global step.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Definition 3.1)][gutsfeld2024temporalteamv3]. -/
def IsStutteringTef (τ : Clock Occ) : Prop :=
  τ.IsMonotone ∧ τ.IsStepwise

/-- **Time evaluation function (tef).** A clock that is strictly monotone and stepwise: every
local clock advances by $0$ or $1$ at each global step, and at least one advances by $1$.
On an empty occurrence type no tef exists.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Definition 3.1)][gutsfeld2024temporalteamv3]. -/
def IsTef (τ : Clock Occ) : Prop :=
  τ.IsStrictlyMonotone ∧ τ.IsStepwise

/-- **Synchronous clock.** All occurrences share the same local position at each global step:
$\tau(i, o_1) = \tau(i, o_2)$ for all $i, o_1, o_2$.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Table 1)][gutsfeld2024temporalteamv3]. -/
def IsSynchronous (τ : Clock Occ) : Prop :=
  ∀ i o₁ o₂, τ i o₁ = τ i o₂

/-- **Synchronous time evaluation function.** A tef that is also synchronous: strictly monotone,
stepwise, and equal across all occurrences at each global step.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Definition 3.1)][gutsfeld2024temporalteamv3]. -/
def IsSynchronousTef (τ : Clock Occ) : Prop :=
  τ.IsTef ∧ τ.IsSynchronous

/-- **Initial clock.** Every occurrence starts at local position $0$ at global time $0$:
$\tau(0, o) = 0$ for all $o$.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Definition 3.1)][gutsfeld2024temporalteamv3]. -/
def IsInitial (τ : Clock Occ) : Prop :=
  ∀ o, τ 0 o = 0

/-- **Clock agreement up to a global time.** Two clocks `τ` and `σ` agree up to time `i` when
$\tau(j, o) = \sigma(j, o)$ for all $j \le i$ and all occurrences $o$.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def AgreesUpTo (τ σ : Clock Occ) (i : ℕ) : Prop :=
  ∀ j, j ≤ i → ∀ o, τ j o = σ j o

/-- **Clock restriction.** Restrict a clock `τ` to the subteam of occurrences in `S : Set Occ`.
Restricting a tef may yield a stuttering tef rather than a tef.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1; §3.2)][gutsfeld2024temporalteamv3]. -/
def restrict (τ : Clock Occ) (S : Set Occ) : Clock S :=
  fun i o => τ i o.1

/-- **Canonical initial synchronous clock.** The clock advancing every occurrence in lockstep with
global time, $\tau(i, o) = i$. When `Occ` is nonempty, this is the unique initial synchronous tef
for `Occ`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.1, Definition 3.1; §3.2)][gutsfeld2024temporalteamv3]. -/
def synchronous (Occ : Type v) : Clock Occ :=
  fun i _ => i

theorem IsTef.isStutteringTef {τ : Clock Occ} (h : τ.IsTef) : τ.IsStutteringTef :=
  ⟨h.1.1, h.2⟩

theorem IsStutteringTef.restrict {τ : Clock Occ} (h : τ.IsStutteringTef) (S : Set Occ) :
    (τ.restrict S).IsStutteringTef :=
  ⟨fun i o => h.1 i o.1, fun i o => h.2 i o.1⟩

theorem not_isTef_of_isEmpty [IsEmpty Occ] (τ : Clock Occ) : ¬τ.IsTef := by
  intro h
  obtain ⟨o, _⟩ := h.1.2 0
  exact isEmptyElim o

theorem synchronous_isInitial : (synchronous Occ).IsInitial :=
  fun _ => rfl

theorem synchronous_isStutteringTef : (synchronous Occ).IsStutteringTef :=
  ⟨fun _ _ => Nat.le_succ _, fun _ _ => le_rfl⟩

theorem synchronous_isSynchronousTef [Nonempty Occ] : (synchronous Occ).IsSynchronousTef := by
  obtain ⟨o₀⟩ := ‹Nonempty Occ›
  exact ⟨⟨⟨fun _ _ => Nat.le_succ _, fun i => ⟨o₀, Nat.lt_succ_self i⟩⟩,
    fun _ _ => le_rfl⟩, fun _ _ _ => rfl⟩

/-- **Uniqueness of the initial synchronous tef.** Any initial synchronous tef equals the
canonical lockstep clock `Clock.synchronous`. -/
theorem eq_synchronous_of_isSynchronousTef_isInitial {τ : Clock Occ}
    (hsync : τ.IsSynchronousTef) (hinit : τ.IsInitial) : τ = synchronous Occ := by
  funext i o
  induction i with
  | zero => exact hinit o
  | succ i ih =>
    obtain ⟨o', hlt⟩ := hsync.1.1.2 i
    have hstep := hsync.1.2 i o
    have heq₀ : τ i o' = τ i o := hsync.2 i o' o
    have heq₁ : τ (i + 1) o' = τ (i + 1) o := hsync.2 (i + 1) o' o
    simp only [synchronous] at ih ⊢
    omega

/-- **Uniqueness of the initial tef on a singleton team.** On a unique occurrence type, every
initial tef advances in lockstep with global time. -/
theorem eq_synchronous_of_unique [Unique Occ] {τ : Clock Occ}
    (htef : τ.IsTef) (hinit : τ.IsInitial) : τ = synchronous Occ :=
  eq_synchronous_of_isSynchronousTef_isInitial
    ⟨htef, fun i o₁ o₂ => by rw [Subsingleton.elim o₁ o₂]⟩ hinit

theorem AgreesUpTo.refl (τ : Clock Occ) (i : ℕ) : τ.AgreesUpTo τ i :=
  fun _ _ _ => rfl

theorem AgreesUpTo.symm {τ σ : Clock Occ} {i : ℕ} (h : τ.AgreesUpTo σ i) : σ.AgreesUpTo τ i :=
  fun j hj o => (h j hj o).symm

theorem AgreesUpTo.trans {τ σ ρ : Clock Occ} {i : ℕ}
    (h₁ : τ.AgreesUpTo σ i) (h₂ : σ.AgreesUpTo ρ i) : τ.AgreesUpTo ρ i :=
  fun j hj o => (h₁ j hj o).trans (h₂ j hj o)

end Clock

/-! ### Syntax and fragments -/

/-- **Temporal team formulas.** Single-sorted negation-normal-form formulas over atomic
propositions `Atom`, generated by positive and negated atoms, conjunction ($\wedge$), split
disjunction ($\vee$), Boolean disjunction ($\vee_{\mathrm{B}}$), next ($\mathsf{X}$), strong
until ($\mathsf{U}$), weak until ($\mathsf{W}$), and existential ($\exists$) and universal
($\forall$) quantifiers over time evaluation functions.

The sublogics TeamLTL, TeamCTL, TeamCTL*, their existential and universal fragments, and their
extensions with Boolean disjunction are selected by `Formula.InFragment`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
inductive Formula (Atom : Type u) : Type u where
  /-- Positive atomic proposition $p$. -/
  | atom (a : Atom)
  /-- Negated atomic proposition $\neg p$. -/
  | negAtom (a : Atom)
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : Formula Atom)
  /-- Split disjunction $\varphi \vee \psi$. -/
  | split (φ ψ : Formula Atom)
  /-- Boolean disjunction $\varphi \vee_{\mathrm{B}} \psi$. -/
  | boolOr (φ ψ : Formula Atom)
  /-- Next operator $\mathsf{X}\varphi$. -/
  | next (φ : Formula Atom)
  /-- Strong until $[\varphi\,\mathsf{U}\,\psi]$. -/
  | until (φ ψ : Formula Atom)
  /-- Weak until $[\varphi\,\mathsf{W}\,\psi]$. -/
  | weakUntil (φ ψ : Formula Atom)
  /-- Existential tef quantifier $\exists\varphi$. -/
  | exists (φ : Formula Atom)
  /-- Universal tef quantifier $\forall\varphi$. -/
  | forall (φ : Formula Atom)
  deriving DecidableEq, Repr

namespace Formula

variable {Atom : Type u}

/-- **TeamLTL syntactic fragment.** Formulas without tef quantifiers (`exists` or `forall`);
Boolean disjunction is permitted iff `allowBoolOr = true`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
def IsTeamLTL (allowBoolOr : Bool := false) : Formula Atom → Prop
  | .atom _ | .negAtom _ => True
  | .and φ ψ | .split φ ψ | .until φ ψ | .weakUntil φ ψ =>
      φ.IsTeamLTL allowBoolOr ∧ ψ.IsTeamLTL allowBoolOr
  | .boolOr φ ψ => allowBoolOr = true ∧ φ.IsTeamLTL allowBoolOr ∧ ψ.IsTeamLTL allowBoolOr
  | .next φ => φ.IsTeamLTL allowBoolOr
  | .exists _ | .forall _ => False

/-- **TeamCTL syntactic fragment.** Formulas in which every temporal operator (`next`, `until`,
`weakUntil`) immediately follows a tef quantifier (`exists` or `forall`), and every tef quantifier
immediately precedes a temporal operator; Boolean disjunction is permitted iff
`allowBoolOr = true`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
def IsTeamCTL (allowBoolOr : Bool := false) : Formula Atom → Prop
  | .atom _ | .negAtom _ => True
  | .and φ ψ | .split φ ψ => φ.IsTeamCTL allowBoolOr ∧ ψ.IsTeamCTL allowBoolOr
  | .boolOr φ ψ => allowBoolOr = true ∧ φ.IsTeamCTL allowBoolOr ∧ ψ.IsTeamCTL allowBoolOr
  | .exists (.next φ) | .forall (.next φ) => φ.IsTeamCTL allowBoolOr
  | .exists (.until φ ψ) | .forall (.until φ ψ) |
    .exists (.weakUntil φ ψ) | .forall (.weakUntil φ ψ) =>
      φ.IsTeamCTL allowBoolOr ∧ ψ.IsTeamCTL allowBoolOr
  | _ => False

/-- **TeamCTL* syntactic fragment.** Unrestricted nesting of temporal operators and tef
quantifiers; Boolean disjunction is permitted iff `allowBoolOr = true`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
def IsTeamCTLStar (allowBoolOr : Bool := false) : Formula Atom → Prop
  | .atom _ | .negAtom _ => True
  | .and φ ψ | .split φ ψ | .until φ ψ | .weakUntil φ ψ =>
      φ.IsTeamCTLStar allowBoolOr ∧ ψ.IsTeamCTLStar allowBoolOr
  | .boolOr φ ψ => allowBoolOr = true ∧ φ.IsTeamCTLStar allowBoolOr ∧ ψ.IsTeamCTLStar allowBoolOr
  | .next φ | .exists φ | .forall φ => φ.IsTeamCTLStar allowBoolOr

/-- **Existential quantifier fragment.** Formulas containing no universal tef quantifier
(`forall`).

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def IsExistential : Formula Atom → Prop
  | .atom _ | .negAtom _ => True
  | .and φ ψ | .split φ ψ | .boolOr φ ψ | .until φ ψ | .weakUntil φ ψ =>
      φ.IsExistential ∧ ψ.IsExistential
  | .next φ | .exists φ => φ.IsExistential
  | .forall _ => False

/-- **Universal quantifier fragment.** Formulas containing no existential tef quantifier
(`exists`).

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def IsUniversal : Formula Atom → Prop
  | .atom _ | .negAtom _ => True
  | .and φ ψ | .split φ ψ | .boolOr φ ψ | .until φ ψ | .weakUntil φ ψ =>
      φ.IsUniversal ∧ ψ.IsUniversal
  | .next φ | .forall φ => φ.IsUniversal
  | .exists _ => False

theorem IsTeamLTL.isTeamCTLStar {allowBoolOr : Bool} {φ : Formula Atom}
    (h : φ.IsTeamLTL allowBoolOr) : φ.IsTeamCTLStar allowBoolOr := by
  induction φ with
  | atom _ | negAtom _ => trivial
  | and _ _ ih₁ ih₂ | split _ _ ih₁ ih₂ | «until» _ _ ih₁ ih₂ | weakUntil _ _ ih₁ ih₂ =>
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | boolOr _ _ ih₁ ih₂ => exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | next _ ih => exact ih h
  | «exists» _ | «forall» _ => exact False.elim h

theorem IsTeamCTL.isTeamCTLStar {allowBoolOr : Bool} {φ : Formula Atom}
    (h : φ.IsTeamCTL allowBoolOr) : φ.IsTeamCTLStar allowBoolOr := by
  match φ with
  | .atom _ | .negAtom _ => trivial
  | .and ψ χ | .split ψ χ =>
    exact ⟨IsTeamCTL.isTeamCTLStar (φ := ψ) h.1, IsTeamCTL.isTeamCTLStar (φ := χ) h.2⟩
  | .boolOr ψ χ =>
    exact ⟨h.1, IsTeamCTL.isTeamCTLStar (φ := ψ) h.2.1, IsTeamCTL.isTeamCTLStar (φ := χ) h.2.2⟩
  | .exists (.next ψ) | .forall (.next ψ) =>
    exact IsTeamCTL.isTeamCTLStar (φ := ψ) h
  | .exists (.until ψ χ) | .forall (.until ψ χ) |
    .exists (.weakUntil ψ χ) | .forall (.weakUntil ψ χ) =>
    exact ⟨IsTeamCTL.isTeamCTLStar (φ := ψ) h.1, IsTeamCTL.isTeamCTLStar (φ := χ) h.2⟩
  | .next _ | .until _ _ | .weakUntil _ _
  | .exists (.atom _) | .exists (.negAtom _) | .exists (.and _ _) | .exists (.split _ _)
  | .exists (.boolOr _ _) | .exists (.exists _) | .exists (.forall _)
  | .forall (.atom _) | .forall (.negAtom _) | .forall (.and _ _) | .forall (.split _ _)
  | .forall (.boolOr _ _) | .forall (.exists _) | .forall (.forall _) =>
    exact False.elim h

/-- **Translation to ordinary LTL formulas.** Maps a temporal team formula to a
`Cslib.LTL.Formula`, translating both split and Boolean disjunction to classical disjunction,
weak until $[\varphi\,\mathsf{W}\,\psi]$ to $(\mathsf{G}\,\varphi) \vee (\varphi\,\mathsf{U}\,
\psi)$, and erasing any tef quantifiers. The translation, with weak until as
$\mathsf{G}\,\varphi \vee (\varphi\,\mathsf{U}\,\psi)$, is derived here. On singleton teams, this
translation preserves satisfaction for all TeamLTL (and TeamLTL($\vee_{\mathrm{B}}$)) formulas
(`Satisfies.singleton_iff_ltl`).

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.5, Proposition 3.5, for singleton satisfaction preservation)][gutsfeld2024temporalteamv3]. -/
def toLTL : Formula Atom → LTL.Formula Atom
  | .atom a => .atom a
  | .negAtom a => .not (.atom a)
  | .and φ ψ => .and φ.toLTL ψ.toLTL
  | .split φ ψ => .or φ.toLTL ψ.toLTL
  | .boolOr φ ψ => .or φ.toLTL ψ.toLTL
  | .next φ => .next φ.toLTL
  | .until φ ψ => .until φ.toLTL ψ.toLTL
  | .weakUntil φ ψ => .or (.always φ.toLTL) (.until φ.toLTL ψ.toLTL)
  | .exists φ => φ.toLTL
  | .forall φ => φ.toLTL

end Formula

/-- **Temporal team logic fragments.** The syntactic fragments defined by Gutsfeld, Meier, Ohrem
and Virtema (§3.2; §3.3): `teamLTL`, `teamCTL`, `existsTeamCTL`, `forallTeamCTL`, `teamCTLStar`,
`existsTeamCTLStar`, `forallTeamCTLStar`, `teamCTLBoolOr` ($\mathrm{TeamCTL}(\vee_{\mathrm{B}})$),
and `existsTeamCTLBoolOr` ($\exists\mathrm{TeamCTL}(\vee_{\mathrm{B}})$).

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
inductive Fragment where
  /-- Quantifier-free linear-time temporal team logic (TeamLTL). -/
  | teamLTL
  /-- Branching-time temporal team logic (TeamCTL). -/
  | teamCTL
  /-- Existential TeamCTL ($\exists\mathrm{TeamCTL}$, no universal modalities). -/
  | existsTeamCTL
  /-- Universal TeamCTL ($\forall\mathrm{TeamCTL}$, no existential modalities). -/
  | forallTeamCTL
  /-- Full branching-time temporal team logic (TeamCTL*). -/
  | teamCTLStar
  /-- Existential TeamCTL* ($\exists\mathrm{TeamCTL}^*$, no $\forall$). -/
  | existsTeamCTLStar
  /-- Universal TeamCTL* ($\forall\mathrm{TeamCTL}^*$, no $\exists$). -/
  | forallTeamCTLStar
  /-- TeamCTL extended with Boolean disjunction ($\mathrm{TeamCTL}(\vee_{\mathrm{B}})$). -/
  | teamCTLBoolOr
  /-- Existential TeamCTL extended with Boolean disjunction
  ($\exists\mathrm{TeamCTL}(\vee_{\mathrm{B}})$). -/
  | existsTeamCTLBoolOr
  deriving DecidableEq, Repr

/-- **Fragment membership.** Characterizes when a temporal team formula belongs to a named
`Fragment`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
def Formula.InFragment {Atom : Type u} : Fragment → Formula Atom → Prop
  | .teamLTL, φ => φ.IsTeamLTL false
  | .teamCTL, φ => φ.IsTeamCTL false
  | .existsTeamCTL, φ => φ.IsTeamCTL false ∧ φ.IsExistential
  | .forallTeamCTL, φ => φ.IsTeamCTL false ∧ φ.IsUniversal
  | .teamCTLStar, φ => φ.IsTeamCTLStar false
  | .existsTeamCTLStar, φ => φ.IsTeamCTLStar false ∧ φ.IsExistential
  | .forallTeamCTLStar, φ => φ.IsTeamCTLStar false ∧ φ.IsUniversal
  | .teamCTLBoolOr, φ => φ.IsTeamCTL true
  | .existsTeamCTLBoolOr, φ => φ.IsTeamCTL true ∧ φ.IsExistential

/-! ### Stuttering temporal team semantics -/

/-- **Temporal team satisfaction.** Evaluates a formula `φ` at `(T, τ, i)`, written
$(T, \tau, i) \models \varphi$ in the source:

- positive/negated atoms hold when every occurrence `o` satisfies/falsifies the atom at local time
  `τ i o`;
- conjunction requires both conjuncts;
- split disjunction requires a partition of `Occ` into disjoint subsets `S₁, S₂` with
  `S₁ ∪ S₂ = Set.univ` on whose restricted teams and clocks the two disjuncts hold;
- Boolean disjunction requires either disjunct on `(T, τ, i)`;
- `next` shifts global time to `i + 1`;
- `until` holds when some `k ≥ i` satisfies `ψ` and every `m` with `i ≤ m < k` satisfies `φ`;
- `weakUntil` holds when for every `k ≥ i`, either `φ` holds at `k` or `ψ` holds at some `m` with
  `i ≤ m ≤ k`;
- `exists` and `forall` quantify over strictly monotone, stepwise tefs `τ'` of `T` agreeing with
  `τ` at all global times `j ≤ i`.

The definition accepts any `Clock Occ` and matches the source's recursive definition on every
stuttering temporal team (`τ.IsStutteringTef`). When `Occ` is empty or `τ` stuttered on `Occ`
before time `i`, no tef agrees with `τ` up to `i`, so `exists φ` is false and `forall φ` is
vacuously true.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2; §3.3)][gutsfeld2024temporalteamv3]. -/
def Satisfies {Atom : Type u} :
    Formula Atom → ∀ {Occ : Type v}, Team Atom Occ → Clock Occ → ℕ → Prop
  | .atom a, _, T, τ, i => ∀ o, a ∈ T o (τ i o)
  | .negAtom a, _, T, τ, i => ∀ o, a ∉ T o (τ i o)
  | .and φ ψ, _, T, τ, i => Satisfies φ T τ i ∧ Satisfies ψ T τ i
  | .split φ ψ, _, T, τ, i =>
      ∃ S₁ S₂ : Set _, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Set.univ ∧
        Satisfies φ (T.restrict S₁) (τ.restrict S₁) i ∧
        Satisfies ψ (T.restrict S₂) (τ.restrict S₂) i
  | .boolOr φ ψ, _, T, τ, i => Satisfies φ T τ i ∨ Satisfies ψ T τ i
  | .next φ, _, T, τ, i => Satisfies φ T τ (i + 1)
  | .until φ ψ, _, T, τ, i =>
      ∃ k, i ≤ k ∧ Satisfies ψ T τ k ∧ ∀ m, i ≤ m → m < k → Satisfies φ T τ m
  | .weakUntil φ ψ, _, T, τ, i =>
      ∀ k, i ≤ k → Satisfies φ T τ k ∨ ∃ m, i ≤ m ∧ m ≤ k ∧ Satisfies ψ T τ m
  | .exists φ, _, T, τ, i =>
      ∃ τ' : Clock _, τ'.IsTef ∧ τ.AgreesUpTo τ' i ∧ Satisfies φ T τ' i
  | .forall φ, _, T, τ, i =>
      ∀ τ' : Clock _, τ'.IsTef → τ.AgreesUpTo τ' i → Satisfies φ T τ' i

namespace Satisfies

variable {Atom : Type u} {Occ : Type v} {T : Team Atom Occ} {τ : Clock Occ} {i : ℕ}
  {φ ψ : Formula Atom} {a : Atom}

@[simp]
theorem atom_iff : Satisfies (.atom a) T τ i ↔ ∀ o, a ∈ T o (τ i o) := Iff.rfl

@[simp]
theorem negAtom_iff : Satisfies (.negAtom a) T τ i ↔ ∀ o, a ∉ T o (τ i o) := Iff.rfl

@[simp]
theorem and_iff : Satisfies (.and φ ψ) T τ i ↔ Satisfies φ T τ i ∧ Satisfies ψ T τ i := Iff.rfl

@[simp]
theorem split_iff :
    Satisfies (.split φ ψ) T τ i ↔
      ∃ S₁ S₂ : Set Occ, Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Set.univ ∧
        Satisfies φ (T.restrict S₁) (τ.restrict S₁) i ∧
        Satisfies ψ (T.restrict S₂) (τ.restrict S₂) i := Iff.rfl

@[simp]
theorem boolOr_iff : Satisfies (.boolOr φ ψ) T τ i ↔ Satisfies φ T τ i ∨ Satisfies ψ T τ i :=
  Iff.rfl

@[simp]
theorem next_iff : Satisfies (.next φ) T τ i ↔ Satisfies φ T τ (i + 1) := Iff.rfl

@[simp]
theorem until_iff :
    Satisfies (.until φ ψ) T τ i ↔
      ∃ k, i ≤ k ∧ Satisfies ψ T τ k ∧ ∀ m, i ≤ m → m < k → Satisfies φ T τ m := Iff.rfl

@[simp]
theorem weakUntil_iff :
    Satisfies (.weakUntil φ ψ) T τ i ↔
      ∀ k, i ≤ k → Satisfies φ T τ k ∨ ∃ m, i ≤ m ∧ m ≤ k ∧ Satisfies ψ T τ m := Iff.rfl

@[simp]
theorem exists_iff :
    Satisfies (.exists φ) T τ i ↔
      ∃ τ' : Clock Occ, τ'.IsTef ∧ τ.AgreesUpTo τ' i ∧ Satisfies φ T τ' i := Iff.rfl

@[simp]
theorem forall_iff :
    Satisfies (.forall φ) T τ i ↔
      ∀ τ' : Clock Occ, τ'.IsTef → τ.AgreesUpTo τ' i → Satisfies φ T τ' i := Iff.rfl

private def equivImage {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂) (S : Set Occ₁) :
    S ≃ (e '' S : Set Occ₂) where
  toFun o := ⟨e o.1, o.1, o.2, rfl⟩
  invFun o := ⟨e.symm o.1, by obtain ⟨x, hx, hxeq⟩ := o.2; simpa [← hxeq] using hx⟩
  left_inv o := Subtype.ext (e.symm_apply_apply o.1)
  right_inv o := Subtype.ext (e.apply_symm_apply o.1)

private def equivPreimage {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂) (S : Set Occ₂) :
    (e ⁻¹' S : Set Occ₁) ≃ S where
  toFun o := ⟨e o.1, o.2⟩
  invFun o := ⟨e.symm o.1, by simp [o.2]⟩
  left_inv o := Subtype.ext (e.symm_apply_apply o.1)
  right_inv o := Subtype.ext (e.apply_symm_apply o.1)

private theorem isTef_comp_equiv {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂) {τ : Clock Occ₂} :
    Clock.IsTef (fun j o => τ j (e o)) ↔ τ.IsTef := by
  constructor
  · rintro ⟨⟨hmono, hstrict⟩, hstep⟩
    refine ⟨⟨fun j o => ?_, fun j => ?_⟩, fun j o => ?_⟩
    · simpa using hmono j (e.symm o)
    · obtain ⟨o, ho⟩ := hstrict j
      exact ⟨e o, ho⟩
    · simpa using hstep j (e.symm o)
  · rintro ⟨⟨hmono, hstrict⟩, hstep⟩
    refine ⟨⟨fun j o => hmono j (e o), fun j => ?_⟩, fun j o => hstep j (e o)⟩
    obtain ⟨o, ho⟩ := hstrict j
    exact ⟨e.symm o, by simpa using ho⟩

/-- **Multiset invariance of satisfaction.** Reindexing occurrences by a bijection
`e : Occ₁ ≃ Occ₂` preserves satisfaction of every temporal team formula, confirming that
`Satisfies` depends only on the multiset of traces and its clock up to index bijection. -/
theorem iff_of_equiv {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂) (φ : Formula Atom)
    (T : Team Atom Occ₂) (τ : Clock Occ₂) (i : ℕ) :
    Satisfies φ (fun o => T (e o)) (fun j o => τ j (e o)) i ↔ Satisfies φ T τ i := by
  induction φ generalizing Occ₁ Occ₂ i with
  | atom a =>
    exact ⟨fun h o => by simpa using h (e.symm o), fun h o => h (e o)⟩
  | negAtom a =>
    exact ⟨fun h o => by simpa using h (e.symm o), fun h o => h (e o)⟩
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ e T τ i) (ih₂ e T τ i)
  | split φ ψ ih₁ ih₂ =>
    constructor
    · rintro ⟨S₁, S₂, hdisj, hunion, h₁, h₂⟩
      refine ⟨e '' S₁, e '' S₂, ?_, ?_,
        (ih₁ (equivImage e S₁) (T.restrict (e '' S₁)) (τ.restrict (e '' S₁)) i).mp h₁,
        (ih₂ (equivImage e S₂) (T.restrict (e '' S₂)) (τ.restrict (e '' S₂)) i).mp h₂⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨o₁, ho₁, rfl⟩ ⟨o₂, ho₂, heq⟩
        exact Set.disjoint_left.mp hdisj ho₁ ((e.injective heq) ▸ ho₂)
      · rw [← Set.image_union, hunion, Set.image_univ, Equiv.range_eq_univ]
    · rintro ⟨S₁, S₂, hdisj, hunion, h₁, h₂⟩
      refine ⟨e ⁻¹' S₁, e ⁻¹' S₂, hdisj.preimage e,
        by rw [← Set.preimage_union, hunion, Set.preimage_univ],
        (ih₁ (equivPreimage e S₁) (T.restrict S₁) (τ.restrict S₁) i).mpr h₁,
        (ih₂ (equivPreimage e S₂) (T.restrict S₂) (τ.restrict S₂) i).mpr h₂⟩
  | boolOr φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ e T τ i) (ih₂ e T τ i)
  | next φ ih =>
    exact ih e T τ (i + 1)
  | «until» φ ψ ih₁ ih₂ =>
    exact exists_congr fun k => and_congr_right fun _ =>
      and_congr (ih₂ e T τ k)
        (forall_congr' fun m => imp_congr_right fun _ => imp_congr_right fun _ => ih₁ e T τ m)
  | weakUntil φ ψ ih₁ ih₂ =>
    exact forall_congr' fun k => imp_congr_right fun _ =>
      or_congr (ih₁ e T τ k)
        (exists_congr fun m => and_congr_right fun _ => and_congr_right fun _ => ih₂ e T τ m)
  | «exists» φ ih =>
    constructor
    · rintro ⟨τ', htef, hagree, hsat⟩
      let σ : Clock Occ₂ := fun j o => τ' j (e.symm o)
      have hσ : (fun j o => σ j (e o)) = τ' := by
        funext j o
        simp [σ]
      refine ⟨σ, (isTef_comp_equiv e).mp (hσ ▸ htef), fun j hj o => ?_, ?_⟩
      · simpa [σ] using hagree j hj (e.symm o)
      · exact (ih e T σ i).mp (hσ ▸ hsat)
    · rintro ⟨τ', htef, hagree, hsat⟩
      exact ⟨fun j o => τ' j (e o), (isTef_comp_equiv e).mpr htef,
        fun j hj o => hagree j hj (e o), (ih e T τ' i).mpr hsat⟩
  | «forall» φ ih =>
    constructor
    · intro h τ' htef hagree
      exact (ih e T τ' i).mp
        (h (fun j o => τ' j (e o)) ((isTef_comp_equiv e).mpr htef)
          (fun j hj o => hagree j hj (e o)))
    · intro h τ' htef hagree
      let σ : Clock Occ₂ := fun j o => τ' j (e.symm o)
      have hσ : (fun j o => σ j (e o)) = τ' := by
        funext j o
        simp [σ]
      have hsat := h σ ((isTef_comp_equiv e).mp (hσ ▸ htef))
        (fun j hj o => by simpa [σ] using hagree j hj (e.symm o))
      exact hσ ▸ (ih e T σ i).mpr hsat

/-- **Empty team property for TeamLTL.** Every TeamLTL (or TeamLTL($\vee_{\mathrm{B}}$)) formula
holds on an empty team under any clock and at any global time. -/
theorem of_isEmpty [IsEmpty Occ] {allowBoolOr : Bool} {φ : Formula Atom}
    (hφ : φ.IsTeamLTL allowBoolOr) (T : Team Atom Occ) (τ : Clock Occ) (i : ℕ) :
    Satisfies φ T τ i := by
  induction φ generalizing Occ i with
  | atom _ | negAtom _ => intro o; exact isEmptyElim o
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 T τ i, ih₂ hφ.2 T τ i⟩
  | split _ _ ih₁ ih₂ =>
    refine ⟨∅, Set.univ, by simp, Set.empty_union _, ?_, ?_⟩
    · exact ih₁ hφ.1 (T.restrict ∅) (τ.restrict ∅) i
    · have : IsEmpty (Set.univ : Set Occ) := ⟨fun o => isEmptyElim o.1⟩
      exact ih₂ hφ.2 (T.restrict Set.univ) (τ.restrict Set.univ) i
  | boolOr _ _ ih₁ _ => exact Or.inl (ih₁ hφ.2.1 T τ i)
  | next _ ih => exact ih hφ T τ (i + 1)
  | «until» _ _ _ ih₂ =>
    exact ⟨i, le_rfl, ih₂ hφ.2 T τ i, fun _ hm hlt => by omega⟩
  | weakUntil _ _ ih₁ _ => exact fun k _ => Or.inl (ih₁ hφ.1 T τ k)
  | «exists» _ | «forall» _ => exact False.elim hφ

end Satisfies

/-! ### Team satisfaction modes -/

/-- **Existential team satisfaction ($T \models_\exists \varphi$).** Holds when $(T, \tau, 0)
\models \varphi$ for some initial tef $\tau$ of $T$. On an empty team this is false, since no
strictly monotone tef exists.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def SatisfiesExists {Atom : Type u} {Occ : Type v} (T : Team Atom Occ) (φ : Formula Atom) : Prop :=
  ∃ τ : Clock Occ, τ.IsTef ∧ τ.IsInitial ∧ Satisfies φ T τ 0

/-- **Universal team satisfaction ($T \models_\forall \varphi$).** Holds when $(T, \tau, 0)
\models \varphi$ for every initial tef $\tau$ of $T$. On an empty team this is vacuously true.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def SatisfiesForall {Atom : Type u} {Occ : Type v} (T : Team Atom Occ) (φ : Formula Atom) : Prop :=
  ∀ τ : Clock Occ, τ.IsTef → τ.IsInitial → Satisfies φ T τ 0

/-- **Synchronous team satisfaction ($T \models_s \varphi$).** Evaluates `φ` at time `0` under the
canonical lockstep clock `Clock.synchronous Occ`. On every nonempty team this agrees with
evaluation under the unique initial synchronous tef (`SatisfiesSync.iff_exists_synchronousTef`);
on an empty team it evaluates under the empty clock so that all TeamLTL formulas hold vacuously.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def SatisfiesSync {Atom : Type u} {Occ : Type v} (T : Team Atom Occ) (φ : Formula Atom) : Prop :=
  Satisfies φ T (Clock.synchronous Occ) 0

/-- **Team satisfaction mode.** Selects existential ($\models_\exists$), universal
($\models_\forall$), or synchronous ($\models_s$) satisfaction of a temporal team formula on a
team.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
inductive SatisfactionMode where
  /-- Existential mode $\models_\exists$: satisfied by some initial tef. -/
  | existential
  /-- Universal mode $\models_\forall$: satisfied by every initial tef. -/
  | universal
  /-- Synchronous mode $\models_s$: satisfied by the synchronous clock. -/
  | synchronous
  deriving DecidableEq, Repr

/-- **Team satisfaction under a chosen mode.** Dispatches `SatisfactionMode` to `SatisfiesExists`,
`SatisfiesForall`, or `SatisfiesSync`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.2)][gutsfeld2024temporalteamv3]. -/
def TeamSatisfies {Atom : Type u} {Occ : Type v} (mode : SatisfactionMode)
    (T : Team Atom Occ) (φ : Formula Atom) : Prop :=
  match mode with
  | .existential => SatisfiesExists T φ
  | .universal => SatisfiesForall T φ
  | .synchronous => SatisfiesSync T φ

theorem SatisfiesSync.iff_exists_synchronousTef {Atom : Type u} {Occ : Type v} [Nonempty Occ]
    (T : Team Atom Occ) (φ : Formula Atom) :
    SatisfiesSync T φ ↔
      ∃ τ : Clock Occ, τ.IsSynchronousTef ∧ τ.IsInitial ∧ Satisfies φ T τ 0 := by
  constructor
  · intro h
    exact ⟨Clock.synchronous Occ, Clock.synchronous_isSynchronousTef,
      Clock.synchronous_isInitial, h⟩
  · rintro ⟨τ, hsync, hinit, hsat⟩
    rwa [Clock.eq_synchronous_of_isSynchronousTef_isInitial hsync hinit] at hsat

theorem SatisfiesExists.iff_of_equiv {Atom : Type u} {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂)
    (T : Team Atom Occ₂) (φ : Formula Atom) :
    SatisfiesExists (fun o => T (e o)) φ ↔ SatisfiesExists T φ := by
  constructor
  · rintro ⟨τ, htef, hinit, hsat⟩
    let σ : Clock Occ₂ := fun j o => τ j (e.symm o)
    have hσ : (fun j o => σ j (e o)) = τ := by funext j o; simp [σ]
    exact ⟨σ, (Satisfies.isTef_comp_equiv e).mp (hσ ▸ htef),
      fun o => by simpa [σ] using hinit (e.symm o),
      (Satisfies.iff_of_equiv e φ T σ 0).mp (hσ ▸ hsat)⟩
  · rintro ⟨τ, htef, hinit, hsat⟩
    exact ⟨fun j o => τ j (e o), (Satisfies.isTef_comp_equiv e).mpr htef,
      fun o => hinit (e o), (Satisfies.iff_of_equiv e φ T τ 0).mpr hsat⟩

theorem SatisfiesForall.iff_of_equiv {Atom : Type u} {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂)
    (T : Team Atom Occ₂) (φ : Formula Atom) :
    SatisfiesForall (fun o => T (e o)) φ ↔ SatisfiesForall T φ := by
  constructor
  · intro h τ htef hinit
    exact (Satisfies.iff_of_equiv e φ T τ 0).mp
      (h _ ((Satisfies.isTef_comp_equiv e).mpr htef) (fun o => hinit (e o)))
  · intro h τ htef hinit
    let σ : Clock Occ₂ := fun j o => τ j (e.symm o)
    have hσ : (fun j o => σ j (e o)) = τ := by funext j o; simp [σ]
    exact hσ ▸ (Satisfies.iff_of_equiv e φ T σ 0).mpr
      (h σ ((Satisfies.isTef_comp_equiv e).mp (hσ ▸ htef))
        (fun o => by simpa [σ] using hinit (e.symm o)))

theorem SatisfiesSync.iff_of_equiv {Atom : Type u} {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂)
    (T : Team Atom Occ₂) (φ : Formula Atom) :
    SatisfiesSync (fun o => T (e o)) φ ↔ SatisfiesSync T φ :=
  Satisfies.iff_of_equiv e φ T (Clock.synchronous Occ₂) 0

theorem TeamSatisfies.iff_of_equiv {Atom : Type u} {Occ₁ Occ₂ : Type v} (e : Occ₁ ≃ Occ₂)
    (mode : SatisfactionMode) (T : Team Atom Occ₂) (φ : Formula Atom) :
    TeamSatisfies mode (fun o => T (e o)) φ ↔ TeamSatisfies mode T φ := by
  cases mode with
  | existential => exact SatisfiesExists.iff_of_equiv e T φ
  | universal => exact SatisfiesForall.iff_of_equiv e T φ
  | synchronous => exact SatisfiesSync.iff_of_equiv e T φ

/-! ### Conservative extension of LTL on singleton teams -/

private theorem satisfies_of_mem_unique {Atom : Type u} {Occ : Type v} [Unique Occ]
    {S : Set Occ} (hmem : (default : Occ) ∈ S) {φ : Formula Atom}
    {T : Team Atom Occ} {i : ℕ}
    (h : Satisfies φ (T.restrict S) ((Clock.synchronous Occ).restrict S) i) :
    Satisfies φ T (Clock.synchronous Occ) i := by
  let e : Occ ≃ S :=
    { toFun := fun _ => ⟨default, hmem⟩
      invFun := fun _ => default
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun o => Subtype.ext (Subsingleton.elim _ o.1) }
  have hT : (fun o => (T.restrict S) (e o)) = T := by
    funext o; simp [Team.restrict, e, Subsingleton.elim o default]
  have h' :=
    (Satisfies.iff_of_equiv e φ (T.restrict S) ((Clock.synchronous Occ).restrict S) i).mpr h
  rwa [hT] at h'

private theorem satisfies_singleton_sync_iff_ltl {Atom : Type u} {Occ : Type v} [Unique Occ]
    {allowBoolOr : Bool} {φ : Formula Atom} (hφ : φ.IsTeamLTL allowBoolOr)
    (T : Team Atom Occ) (i : ℕ) :
    Satisfies φ T (Clock.synchronous Occ) i ↔
      LTL.Word.SatisfiesAt (fun s a => a ∈ s) (T default) i φ.toLTL := by
  induction φ generalizing i with
  | atom a =>
    simp only [Satisfies.atom_iff, Clock.synchronous, Formula.toLTL,
      LTL.Word.SatisfiesAt, LTL.Word.Satisfies, ωSequence.drop]
    exact ⟨fun h => by simpa using h default, fun h o => by
      rw [Subsingleton.elim o default]; simpa using h⟩
  | negAtom a =>
    simp only [Satisfies.negAtom_iff, Clock.synchronous, Formula.toLTL,
      LTL.Word.SatisfiesAt, LTL.Word.Satisfies, ωSequence.drop]
    exact ⟨fun h => by simpa using h default, fun h o => by
      rw [Subsingleton.elim o default]; simpa using h⟩
  | and φ ψ ih₁ ih₂ =>
    simp only [Satisfies.and_iff, Formula.toLTL, LTL.Word.SatisfiesAt, LTL.Word.Satisfies]
    exact and_congr (ih₁ hφ.1 i) (ih₂ hφ.2 i)
  | split φ ψ ih₁ ih₂ =>
    simp only [Satisfies.split_iff, Formula.toLTL, LTL.Word.SatisfiesAt,
      LTL.Word.Satisfies.or_iff]
    constructor
    · rintro ⟨S₁, S₂, _, hunion, h₁, h₂⟩
      have hmem : (default : Occ) ∈ S₁ ∪ S₂ := by rw [hunion]; trivial
      rcases hmem with hmem₁ | hmem₂
      · exact Or.inl ((ih₁ hφ.1 i).mp (satisfies_of_mem_unique hmem₁ h₁))
      · exact Or.inr ((ih₂ hφ.2 i).mp (satisfies_of_mem_unique hmem₂ h₂))
    · rintro (h₁ | h₂)
      · refine ⟨Set.univ, ∅, by simp, Set.union_empty _,
          (Satisfies.iff_of_equiv (Equiv.Set.univ Occ) φ T (Clock.synchronous Occ) i).mpr
            ((ih₁ hφ.1 i).mpr h₁),
          Satisfies.of_isEmpty hφ.2 _ _ i⟩
      · refine ⟨∅, Set.univ, by simp, Set.empty_union _,
          Satisfies.of_isEmpty hφ.1 _ _ i,
          (Satisfies.iff_of_equiv (Equiv.Set.univ Occ) ψ T (Clock.synchronous Occ) i).mpr
            ((ih₂ hφ.2 i).mpr h₂)⟩
  | boolOr φ ψ ih₁ ih₂ =>
    simp only [Satisfies.boolOr_iff, Formula.toLTL, LTL.Word.SatisfiesAt,
      LTL.Word.Satisfies.or_iff]
    exact or_congr (ih₁ hφ.2.1 i) (ih₂ hφ.2.2 i)
  | next φ ih =>
    rw [Satisfies.next_iff, ih hφ (i + 1)]
    simp only [Formula.toLTL, LTL.Word.SatisfiesAt, LTL.Word.Satisfies.next_iff,
      ωSequence.drop_drop]
  | «until» φ ψ ih₁ ih₂ =>
    rw [Satisfies.until_iff]
    simp only [Formula.toLTL, LTL.Word.SatisfiesAt, LTL.Word.Satisfies.until_iff,
      ωSequence.drop_drop]
    constructor
    · rintro ⟨k, hik, hψ, hφm⟩
      refine ⟨k - i, ?_, fun j hj => ?_⟩
      · have hk : i + (k - i) = k := by omega
        rw [hk]
        exact (ih₂ hφ.2 k).mp hψ
      · exact (ih₁ hφ.1 (i + j)).mp (hφm (i + j) (by omega) (by omega))
    · rintro ⟨k, hψ, hφj⟩
      refine ⟨i + k, Nat.le_add_right i k, (ih₂ hφ.2 (i + k)).mpr hψ, fun m him hmk => ?_⟩
      have hm : i + (m - i) = m := by omega
      have h := hφj (m - i) (by omega)
      rw [hm] at h
      exact (ih₁ hφ.1 m).mpr h
  | weakUntil φ ψ ih₁ ih₂ =>
    rw [Satisfies.weakUntil_iff]
    simp only [Formula.toLTL, LTL.Word.SatisfiesAt, LTL.Word.Satisfies.or_iff,
      LTL.Word.Satisfies.always_iff, LTL.Word.Satisfies.until_iff, ωSequence.drop_drop]
    constructor
    · intro h
      classical
      by_cases hall : ∀ k, i ≤ k → Satisfies φ T (Clock.synchronous Occ) k
      · left
        intro k
        exact (ih₁ hφ.1 (i + k)).mp (hall (i + k) (Nat.le_add_right i k))
      · right
        have hex : ∃ n, ¬Satisfies φ T (Clock.synchronous Occ) (i + n) := by
          by_contra hno
          apply hall
          intro k hik
          have hk : i + (k - i) = k := by omega
          by_contra hnk
          have hnk' : ¬Satisfies φ T (Clock.synchronous Occ) (i + (k - i)) := by rwa [hk]
          exact hno ⟨k - i, hnk'⟩
        let n₀ := Nat.find hex
        have hn₀ : ¬Satisfies φ T (Clock.synchronous Occ) (i + n₀) := Nat.find_spec hex
        have hmin : ∀ j < n₀, Satisfies φ T (Clock.synchronous Occ) (i + j) := fun j hj =>
          Classical.byContradiction (Nat.find_min hex hj)
        rcases h (i + n₀) (Nat.le_add_right i n₀) with hφn | ⟨m, him, hmn, hψm⟩
        · exact (hn₀ hφn).elim
        · refine ⟨m - i, ?_, fun j hj => ?_⟩
          · have hm : i + (m - i) = m := by omega
            rw [hm]
            exact (ih₂ hφ.2 m).mp hψm
          · exact (ih₁ hφ.1 (i + j)).mp (hmin j (by omega))
    · rintro (hall | ⟨k, hψ, hφj⟩) m him
      · left
        have hm : i + (m - i) = m := by omega
        have h := hall (m - i)
        rw [hm] at h
        exact (ih₁ hφ.1 m).mpr h
      · by_cases hlt : m < i + k
        · left
          have hm : i + (m - i) = m := by omega
          have h := hφj (m - i) (by omega)
          rw [hm] at h
          exact (ih₁ hφ.1 m).mpr h
        · right
          exact ⟨i + k, Nat.le_add_right i k, by omega, (ih₂ hφ.2 (i + k)).mpr hψ⟩
  | «exists» _ | «forall» _ => exact False.elim hφ

/-- **TeamLTL conservatively extends LTL on singleton teams.** For any singleton team
(`Unique Occ`), any initial tef `τ`, any TeamLTL (or TeamLTL($\vee_{\mathrm{B}}$)) formula `φ`,
and any position `i`, $(T, \tau, i) \models \varphi$ if and only if the sole trace satisfies
`φ.toLTL` at position `i` under ordinary LTL ω-word semantics. The source states the case
`i = 0` for TeamLTL formulas; the extension to every position `i` and to Boolean disjunction is
derived here.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.5, Proposition 3.5)][gutsfeld2024temporalteamv3]. -/
theorem Satisfies.singleton_iff_ltl {Atom : Type u} {Occ : Type v} [Unique Occ]
    {allowBoolOr : Bool} {φ : Formula Atom} (hφ : φ.IsTeamLTL allowBoolOr)
    (T : Team Atom Occ) (τ : Clock Occ) (hτ : τ.IsTef) (hinit : τ.IsInitial) (i : ℕ) :
    Satisfies φ T τ i ↔ LTL.Word.SatisfiesAt (fun s a => a ∈ s) (T default) i φ.toLTL := by
  rw [Clock.eq_synchronous_of_unique hτ hinit]
  exact satisfies_singleton_sync_iff_ltl hφ T i

/-- **Team-level LTL agreement on singleton teams.** On a singleton team, existential, universal,
and synchronous TeamLTL satisfaction all coincide with ordinary LTL ω-word satisfaction at time
zero. The extension to Boolean disjunction is derived here.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§3.5, Proposition 3.5)][gutsfeld2024temporalteamv3]. -/
theorem TeamSatisfies.singleton_iff_ltl {Atom : Type u} {Occ : Type v} [Unique Occ]
    {allowBoolOr : Bool} {φ : Formula Atom} (hφ : φ.IsTeamLTL allowBoolOr)
    (mode : SatisfactionMode) (T : Team Atom Occ) :
    TeamSatisfies mode T φ ↔ LTL.Word.Satisfies (fun s a => a ∈ s) (T default) φ.toLTL := by
  have hsync : Satisfies φ T (Clock.synchronous Occ) 0 ↔
      LTL.Word.Satisfies (fun s a => a ∈ s) (T default) φ.toLTL :=
    (satisfies_singleton_sync_iff_ltl hφ T 0).trans LTL.Word.satisfiesAt_zero
  cases mode with
  | existential =>
    constructor
    · rintro ⟨τ, htef, hinit, hsat⟩
      exact hsync.mp (Clock.eq_synchronous_of_unique htef hinit ▸ hsat)
    · intro h
      exact ⟨Clock.synchronous Occ, Clock.synchronous_isSynchronousTef.1,
        Clock.synchronous_isInitial, hsync.mpr h⟩
  | universal =>
    constructor
    · intro h
      exact hsync.mp (h (Clock.synchronous Occ) Clock.synchronous_isSynchronousTef.1
        Clock.synchronous_isInitial)
    · intro h τ htef hinit
      rw [Clock.eq_synchronous_of_unique htef hinit]
      exact hsync.mpr h
  | synchronous => exact hsync

/-! ### Rooted Kripke structures and model checking -/

/-- **Initialized infinite path of a Kripke structure.** An infinite run $\sigma : \mathbb{N} \to
\text{State}$ of `K.lts` starting in `K.initial`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2)][gutsfeld2024temporalteamv3]. -/
abbrev InitializedPath {State : Type v} {Atom : Type u} (K : KripkeStructure State Atom) :=
  {σ : ℕ → State // σ 0 ∈ K.initial ∧ K.lts.OmegaRun σ}

/-- **Trace of a state sequence.** Maps an infinite state sequence $\sigma : \mathbb{N} \to
\text{State}$ to the trace $t(\sigma) \in (2^{\mathsf{AP}})^\omega$ whose $i$-th letter is the set
of atoms labelling $\sigma(i)$ in `K`.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2)][gutsfeld2024temporalteamv3]. -/
def pathTrace {State : Type v} {Atom : Type u}
    (K : KripkeStructure State Atom) (σ : ℕ → State) : Trace Atom :=
  ⟨fun i => {a | K.label (σ i) a}⟩

/-- **Multiset of traces of a Kripke structure ($\mathrm{Traces}(\mathfrak{K})$).** The team
indexed by all initialized infinite paths $\sigma$ of `K`, carrying one occurrence of
`pathTrace K σ` for each distinct path $\sigma$ rather than deduplicating identical traces.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2)][gutsfeld2024temporalteamv3]. -/
def traceTeam {State : Type v} {Atom : Type u}
    (K : KripkeStructure State Atom) : Team Atom (InitializedPath K) :=
  fun σ => pathTrace K σ.1

/-- **Finite rooted serial Kripke structure.** A Kripke structure $\mathfrak{K} = (W, R, \eta, r)$
as used by Gutsfeld, Meier, Ohrem and Virtema (§2): a `Cslib.KripkeStructure` with finitely many
states, a single distinguished initial state `root` (ensuring nonemptiness of the state space),
and a left-total transition relation (`CTL.Serial`).

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2)][gutsfeld2024temporalteamv3]. -/
structure RootedKripkeStructure (State : Type v) (Atom : Type u)
    extends KripkeStructure State Atom where
  /-- The designated initial state $r \in W$. -/
  root : State
  /-- The state space $W$ is finite. -/
  finite : Finite State
  /-- The initial-state set is the singleton `{root}`. -/
  initial_eq : initial = {root}
  /-- Every state has at least one successor (left-totality of $R$). -/
  serial : CTL.Serial lts

namespace RootedKripkeStructure

variable {State : Type v} {Atom : Type u}

/-- Every finite rooted serial Kripke structure has at least one initialized infinite path
starting from its root. -/
theorem nonempty_initializedPath (K : RootedKripkeStructure State Atom) :
    Nonempty (InitializedPath K.toKripkeStructure) := by
  obtain ⟨σ, hagree, hrun⟩ :=
    CTL.exists_omegaRun_extending_of_serial K.serial (ss := fun _ => K.root) (k := 0)
      LTS.finiteRun_zero
  refine ⟨⟨σ, ?_, hrun⟩⟩
  rw [K.initial_eq, Set.mem_singleton_iff]
  exact hagree 0 le_rfl

/-- The path team $\mathrm{Traces}(\mathfrak{K})$ of a finite rooted serial Kripke structure
always admits an initial tef (for instance, the canonical synchronous tef). -/
theorem exists_initial_tef (K : RootedKripkeStructure State Atom) :
    ∃ τ : Clock (InitializedPath K.toKripkeStructure), τ.IsTef ∧ τ.IsInitial := by
  have := K.nonempty_initializedPath
  exact ⟨Clock.synchronous _, Clock.synchronous_isSynchronousTef.1, Clock.synchronous_isInitial⟩

end RootedKripkeStructure

/-- **Model-checking problem for temporal team logics.** For a syntactic fragment `F`, a
satisfaction mode `mode`, a finite rooted serial Kripke structure `K`, and a formula `φ`, this
holds when `φ` belongs to `F` and $\mathrm{Traces}(K) \models_{\mathrm{mode}} \varphi$.

In particular, `ModelCheck F .existential K φ` asks whether `φ` lies in `F` and
$\mathrm{Traces}(K) \models_\exists \varphi$, and `ModelCheck .existsTeamCTLBoolOr .existential`
is the existential $\exists\mathrm{TeamCTL}(\vee_{\mathrm{B}})$ model-checking problem.

Source: [J. O. Gutsfeld, A. Meier, C. Ohrem and J. Virtema, *Temporal Team Semantics Revisited*
(§2; §3.2)][gutsfeld2024temporalteamv3]. -/
def ModelCheck {State : Type v} {Atom : Type u} (F : Fragment) (mode : SatisfactionMode)
    (K : RootedKripkeStructure State Atom) (φ : Formula Atom) : Prop :=
  φ.InFragment F ∧ TeamSatisfies mode (traceTeam K.toKripkeStructure) φ

end Cslib.TemporalTeam
