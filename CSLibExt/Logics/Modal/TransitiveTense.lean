/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.Modal.StandardTranslation
public import Cslib.Logics.Modal.Unary.Basic

@[expose] public section

/-!
# Normal extensions of transitive tense logic

Tense formulas use the two unary modalities of CSLib over countably many atoms.
They look forward and backward along one relation. The least tense logic is obtained by
adding the two converse axioms to normal bimodal logic, and its transitive extension adds
the future-diamond transitivity axiom. We define extensions, frame validity and properties
of extensions, and prove soundness of the transitive calculus on transitive frames.

Source: Chen and Takahashi, *Most Properties are Undecidable for Transitive Tense Logics*,
[§§2.1–2.2](https://arxiv.org/abs/2606.31863v1). We do not prove any undecidability result
or the completeness of the transitive calculus here.
-/

namespace Cslib.Modal.Tense

open Cslib.Logic.Modal

universe u

/-- The two directions of the accessibility relation. -/
inductive Direction where
  | future
  | past
  deriving DecidableEq

/-- Two unary modal operators in CSLib's modal signature. -/
abbrev Signature := PFunctor.linear.{0, 0} Direction

/-- Tense formulas with a countably infinite alphabet of propositional atoms. -/
abbrev Formula := Proposition Signature ℕ

/-- Possibility in the indicated direction. -/
def dia (d : Direction) (p : Formula) : Formula := .triangle d fun _ => p

/-- Necessity in the indicated direction, dual to possibility. -/
def box (d : Direction) (p : Formula) : Formula := .not (dia d (.not p))

/-- Simultaneously replace every propositional atom by the assigned formula. -/
def substitute (σ : ℕ → Formula) : Formula → Formula
  | .atom a => σ a
  | .false => .false
  | .not p => .not (substitute σ p)
  | .or p q => .or (substitute σ p) (substitute σ q)
  | .triangle d ps => .triangle d fun i => substitute σ (ps i)

/-- Boolean evaluation of the propositional skeleton, treating each modal subformula as a letter. -/
def booleanEval (ν : Formula → Prop) : Formula → Prop
  | .false => False
  | .not p => ¬booleanEval ν p
  | .or p q => booleanEval ν p ∨ booleanEval ν q
  | p@(.atom _) => ν p
  | p@(.triangle _ _) => ν p

/-- A tautology of the propositional skeleton, with repeated modal subformulas sharing a value. -/
def IsTautology (p : Formula) : Prop := ∀ ν, booleanEval ν p

/-- The distribution axiom for a normal modality. -/
def axiomK (d : Direction) (p q : Formula) : Formula :=
  (box d (p.imp q)).imp ((box d p).imp (box d q))

/-- One converse axiom, `p → □◇⁻ p`. -/
def axiomConverseFuture (p : Formula) : Formula :=
  p.imp (box .future (dia .past p))

/-- The other converse axiom, `p → □⁻◇ p`. -/
def axiomConversePast (p : Formula) : Formula :=
  p.imp (box .past (dia .future p))

/-- The transitivity axiom, `◇◇p → ◇p`. -/
def axiom4 (p : Formula) : Formula := (dia .future (dia .future p)).imp (dia .future p)

/-- A normal bimodal theory that contains the converse axioms. -/
structure Logic where
  /-- The set of theorems. -/
  theorems : Set Formula
  tautology : ∀ {p}, IsTautology p → p ∈ theorems
  normal : ∀ d p q, axiomK d p q ∈ theorems
  converseFuture : ∀ p, axiomConverseFuture p ∈ theorems
  conversePast : ∀ p, axiomConversePast p ∈ theorems
  modusPonens : ∀ {p q}, p ∈ theorems → p.imp q ∈ theorems → q ∈ theorems
  necessitate : ∀ d {p}, p ∈ theorems → box d p ∈ theorems
  substitution : ∀ σ {p}, p ∈ theorems → substitute σ p ∈ theorems

/-- Derivability in the tense calculus from an arbitrary set of additional axioms. -/
inductive Derivable (A : Set Formula) : Formula → Prop where
  | axiom {p : Formula} : p ∈ A → Derivable A p
  | tautology {p : Formula} : IsTautology p → Derivable A p
  | normal (d : Direction) (p q : Formula) : Derivable A (axiomK d p q)
  | converseFuture (p : Formula) : Derivable A (axiomConverseFuture p)
  | conversePast (p : Formula) : Derivable A (axiomConversePast p)
  | modusPonens {p q : Formula} : Derivable A p → Derivable A (p.imp q) → Derivable A q
  | necessitate (d : Direction) {p : Formula} : Derivable A p → Derivable A (box d p)
  | substitution (σ : ℕ → Formula) {p : Formula} : Derivable A p → Derivable A (substitute σ p)

/-- The least tense logic containing the given axioms. -/
def generated (A : Set Formula) : Logic where
  theorems := {p | Derivable A p}
  tautology := Derivable.tautology
  normal := Derivable.normal
  converseFuture := Derivable.converseFuture
  conversePast := Derivable.conversePast
  modusPonens := Derivable.modusPonens
  necessitate := Derivable.necessitate
  substitution := Derivable.substitution

/-- Every tense logic that contains the generators contains the generated logic. -/
theorem generated_le {A : Set Formula} {L : Logic} (hA : A ⊆ L.theorems) :
    (generated A).theorems ⊆ L.theorems := by
  intro p hp
  change Derivable A p at hp
  induction hp with
  | «axiom» hp => exact hA hp
  | tautology hp => exact L.tautology hp
  | normal d p q => exact L.normal d p q
  | converseFuture p => exact L.converseFuture p
  | conversePast p => exact L.conversePast p
  | modusPonens _ _ hp hi => exact L.modusPonens hp hi
  | necessitate d _ hp => exact L.necessitate d hp
  | substitution σ _ hp => exact L.substitution σ hp

/-- The least tense logic, `Kₜ`. -/
def kt : Logic := generated ∅

/-- Adjoin additional axioms to a tense logic. -/
def Logic.extend (L : Logic) (A : Set Formula) : Logic := generated (L.theorems ∪ A)

/-- An extension is included in any tense logic that contains its base and its additional axioms. -/
theorem Logic.extend_le {L K : Logic} {A : Set Formula}
    (hL : L.theorems ⊆ K.theorems) (hA : A ⊆ K.theorems) :
    (L.extend A).theorems ⊆ K.theorems := generated_le (Set.union_subset hL hA)

/-- `K4ₜ` is the least tense logic containing the transitivity scheme. -/
def k4t : Logic := kt.extend (Set.range axiom4)

/-- The normal extensions of `L`, ordered by inclusion of theorems. -/
def Logic.normalExtensions (L : Logic) : Set Logic := {K | L.theorems ⊆ K.theorems}

/-- A logic is consistent if it does not prove falsity. -/
def Logic.IsConsistent (L : Logic) : Prop := (⊥ : Formula) ∉ L.theorems

/-- A nonempty Kripke frame for tense logic uses one accessibility relation. -/
structure KripkeFrame where
  /-- The carrier of worlds. -/
  World : Type u
  nonempty : Nonempty World
  rel : World → World → Prop

/-- Interpret the future along `R` and the past along its converse. -/
def directionRel {W : Type u} (R : W → W → Prop) : Direction → W → W → Prop
  | .future => R
  | .past => flip R

/-- The CSLib frame and valuation induced by a single relation. -/
def model {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop) : Model W Signature ℕ where
  toFrame := Cslib.Frame.ofRelations (directionRel R)
  v := V

/-- An existential witness for the diamond follows the requested direction. -/
theorem satisfies_dia {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop)
    (w : W) (d : Direction) (p : Formula) :
    Satisfies (model R V) w (dia d p) ↔ ∃ v, directionRel R d w v ∧ Satisfies (model R V) v p := by
  constructor
  · rintro ⟨ws, hr, h⟩
    exact ⟨ws PUnit.unit, hr, h PUnit.unit⟩
  · rintro ⟨v, hr, h⟩
    exact ⟨fun _ => v, hr, fun _ => h⟩

/-- A box checks all worlds in the indicated direction. -/
theorem satisfies_box {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop)
    (w : W) (d : Direction) (p : Formula) :
    Satisfies (model R V) w (box d p) ↔ ∀ v, directionRel R d w v → Satisfies (model R V) v p := by
  classical
  change (¬ Satisfies (model R V) w (dia d (.not p))) ↔ _
  rw [satisfies_dia]
  constructor
  · intro hn v hv
    by_contra hp
    exact hn ⟨v, hv, hp⟩
  · rintro h ⟨v, hv, hn⟩
    exact hn (h v hv)

/-- Interpreting a substitution evaluates each assigned formula at the current world. -/
theorem satisfies_substitute {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop)
    (σ : ℕ → Formula) (p : Formula) (w : W) :
    Satisfies (model R V) w (substitute σ p) ↔
      Satisfies (model R fun v a => Satisfies (model R V) v (σ a)) w p := by
  induction p generalizing w with
  | atom a => rfl
  | false => rfl
  | not p ih => exact not_congr (ih w)
  | or p q ihp ihq => exact or_congr (ihp w) (ihq w)
  | triangle d ps ih =>
    exact exists_congr fun ws => and_congr Iff.rfl (forall_congr' fun i => ih i (ws i))

/-- The propositional skeleton is sound if its modal letters are assigned their actual truth. -/
theorem booleanEval_satisfies {W : Type u} (m : Model W Signature ℕ) (w : W) (p : Formula) :
    booleanEval (Satisfies m w) p ↔ Satisfies m w p := by
  induction p with
  | atom a => rfl
  | false => rfl
  | not p ih => exact not_congr ih
  | or p q ihp ihq => exact or_congr ihp ihq
  | triangle d ps ih => rfl

/-- Global validity on a relation, over every valuation. -/
def Valid {W : Type u} (R : W → W → Prop) (p : Formula) : Prop :=
  ∀ (V : W → ℕ → Prop) (w : W), Satisfies (model R V) w p

/-- The tense calculus is sound on any frame validating its additional axioms. -/
theorem Derivable.valid {A : Set Formula} {p : Formula} {W : Type u} (R : W → W → Prop)
    (hA : ∀ q ∈ A, Valid R q) (h : Derivable A p) : Valid R p := by
  induction h with
  | «axiom» hp => exact hA _ hp
  | tautology hp =>
    intro V w
    exact (booleanEval_satisfies (model R V) w _).mp (hp _)
  | normal d p q =>
    intro V w
    classical
    by_cases h₁ : Satisfies (model R V) w (box d (p.imp q))
    · by_cases h₂ : Satisfies (model R V) w (box d p)
      · apply Or.inr ∘ Or.inr
        apply (satisfies_box R V w d q).mpr
        intro v hv
        have h := (satisfies_box R V w d (p.imp q)).mp h₁ v hv
        rcases h with hn | hq
        · exact (hn ((satisfies_box R V w d p).mp h₂ v hv)).elim
        · exact hq
      · exact Or.inr (Or.inl h₂)
    · exact Or.inl h₁
  | converseFuture p =>
    intro V w
    classical
    by_cases hp : Satisfies (model R V) w p
    · apply Or.inr
      exact (satisfies_box R V w .future _).mpr fun v hv =>
        (satisfies_dia R V v .past p).mpr ⟨w, hv, hp⟩
    · exact Or.inl hp
  | conversePast p =>
    intro V w
    classical
    by_cases hp : Satisfies (model R V) w p
    · apply Or.inr
      exact (satisfies_box R V w .past _).mpr fun v hv =>
        (satisfies_dia R V v .future p).mpr ⟨w, hv, hp⟩
    · exact Or.inl hp
  | modusPonens hp hi ihp ihi =>
    intro V w
    rcases ihi V w with hneg | hq
    · exact (hneg (ihp V w)).elim
    · exact hq
  | necessitate d hp ih =>
    intro V w
    exact (satisfies_box R V w d _).mpr fun v _ => ih V v
  | substitution σ hp ih =>
    intro V w
    exact (satisfies_substitute R V σ _ w).mpr (ih _ w)

/-- Transitivity validates axiom 4. -/
theorem valid_axiom4 {W : Type u} {R : W → W → Prop}
    (hR : ∀ ⦃x y z⦄, R x y → R y z → R x z) (p : Formula) :
    Valid R (axiom4 p) := by
  intro V w
  classical
  by_cases h : Satisfies (model R V) w (dia .future (dia .future p))
  · obtain ⟨v, hwv, hv⟩ := (satisfies_dia R V w .future _).mp h
    obtain ⟨z, hvz, hz⟩ := (satisfies_dia R V v .future p).mp hv
    exact Or.inr ((satisfies_dia R V w .future p).mpr ⟨z, hR hwv hvz, hz⟩)
  · exact Or.inl h

/-- Validity of the single-variable axiom detects transitivity of the relation. -/
theorem valid_axiom4_iff {W : Type u} (R : W → W → Prop) :
    Valid R (axiom4 (.atom 0)) ↔ ∀ ⦃x y z⦄, R x y → R y z → R x z := by
  constructor
  · intro h x y z hxy hyz
    let V : W → ℕ → Prop := fun w _ => w = z
    have h₂ : Satisfies (model R V) x (dia .future (dia .future (.atom 0))) :=
      (satisfies_dia R V x .future _).mpr
        ⟨y, hxy, (satisfies_dia R V y .future _).mpr ⟨z, hyz, rfl⟩⟩
    rcases h V x with hn | h₁
    · exact (hn h₂).elim
    · obtain ⟨v, hv, he⟩ := (satisfies_dia R V x .future _).mp h₁
      change v = z at he
      exact he ▸ hv
  · intro hR
    exact valid_axiom4 hR _

/-- Every theorem of `K4ₜ` is valid on every transitive relation. -/
theorem k4t_sound {W : Type u} {R : W → W → Prop}
    (hR : ∀ ⦃x y z⦄, R x y → R y z → R x z) {p : Formula}
    (hp : p ∈ k4t.theorems) : Valid R p := by
  change Derivable (kt.theorems ∪ Set.range axiom4) p at hp
  apply Derivable.valid R _ hp
  intro q hq
  rcases hq with hq | ⟨r, rfl⟩
  · exact Derivable.valid R (by simp) hq
  · exact valid_axiom4 hR r

/-- Formulas valid on all members of a class of Kripke frames. -/
def frameTheory (K : Set (KripkeFrame.{u})) : Set Formula := {p | ∀ F ∈ K, Valid F.rel p}

/-- The Kripke frames validating all theorems of a logic. -/
def validatingFrames (L : Logic) : Set (KripkeFrame.{u}) :=
  {F | ∀ p ∈ L.theorems, Valid F.rel p}

/-- A logic is Kripke complete if it is determined by its validating Kripke frames. -/
def Logic.KripkeComplete (L : Logic) : Prop :=
  L.theorems = frameTheory (validatingFrames.{u} L)

/-- A logic has the finite model property when its finite validating frames determine it. -/
def Logic.FiniteModelProperty (L : Logic) : Prop :=
  L.theorems = frameTheory {F : KripkeFrame.{u} | F ∈ validatingFrames L ∧ Finite F.World}

/-- A logic is tabular if it is the logic of one finite frame. -/
def Logic.Tabular (L : Logic) : Prop :=
  ∃ F : KripkeFrame.{u}, Finite F.World ∧ L.theorems = {p | Valid F.rel p}

/-- A logic is first-order definable when some first-order definable class of frames determines it.
The class need not be the class of all validating frames. -/
def Logic.FirstOrderDefinable (L : Logic) : Prop :=
  ∃ T : frameLanguage.{0}.Theory, L.theorems = frameTheory {F : KripkeFrame.{u} |
    letI : frameLanguage.{0}.Structure F.World := frameStructure F.rel
    FirstOrder.Language.Theory.Model F.World T}

/-- A formula over the atoms numbered below `n`, including underneath modalities. -/
def Over (n : ℕ) : Formula → Prop
  | .atom a => a < n
  | .false => True
  | .not p => Over n p
  | .or p q => Over n p ∧ Over n q
  | .triangle _ ps => ∀ i, Over n (ps i)

/-- A logic is locally tabular when its formulas on each initial finite alphabet have
finitely many representatives up to provable equivalence. -/
def Logic.LocallyTabular (L : Logic) : Prop :=
  ∀ n : ℕ, ∃ reps : Finset Formula, (∀ q ∈ reps, Over n q) ∧
    ∀ p, Over n p → ∃ q ∈ reps, p.iff q ∈ L.theorems

/-- The conjunction of a finite list of formulas, with truth for the empty list. -/
def conjoin (ps : List Formula) : Formula := ps.foldr Proposition.and (⊤ : Formula)

/-- A set is consistent relative to a logic when no finite list from it proves falsity. -/
def Logic.IsConsistentSet (L : Logic) (X : Set Formula) : Prop :=
  ∀ ps : List Formula, (∀ p ∈ ps, p ∈ X) → (conjoin ps).imp (⊥ : Formula) ∉ L.theorems

/-- Worlds in the canonical frame are inclusion-maximal consistent sets. -/
abbrev CanonicalWorld (L : Logic) :=
  {X : Set Formula // L.IsConsistentSet X ∧ ∀ Y, X ⊆ Y → L.IsConsistentSet Y → Y = X}

/-- A canonical successor satisfies every necessity in its predecessor. -/
def canonicalRel (L : Logic) (x y : CanonicalWorld L) : Prop :=
  ∀ p, box .future p ∈ x.val → p ∈ y.val

/-- Canonicity is validity in the canonical frame under every valuation, not just the
valuation given by membership of atoms in the maximal consistent sets. -/
def Logic.IsCanonical (L : Logic) : Prop := L.theorems = {p | Valid (canonicalRel L) p}

/-- A fixed enumeration of the two modalities. -/
def Direction.code : Direction → ℕ
  | .future => 0
  | .past => 1

private theorem Direction.code_injective : Function.Injective Direction.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Direction.code]

/-- A fixed syntactic code, with disjoint tags for atoms, falsity, negation, disjunction
and a modal application. A modal application records its direction and its single argument. -/
def code : Formula → ℕ
  | .atom a => Nat.pair 0 a
  | .false => Nat.pair 1 0
  | .not p => Nat.pair 2 (code p)
  | .or p q => Nat.pair 3 (Nat.pair (code p) (code q))
  | .triangle d ps => Nat.pair 4 (Nat.pair d.code (code (ps PUnit.unit)))

/-- The syntactic code distinguishes formulas, including the direction of each modality. -/
theorem code_injective : Function.Injective code := by
  intro p q h
  induction p generalizing q with
  | atom a => cases q <;> simp_all [code, Nat.pair_eq_pair]
  | false => cases q <;> simp_all [code, Nat.pair_eq_pair]
  | not p ih =>
    cases q with
    | not q =>
      simp only [code, Nat.pair_eq_pair, true_and] at h
      exact congrArg Proposition.not (ih h)
    | _ => simp [code, Nat.pair_eq_pair] at h
  | or p r ihp ihr =>
    cases q with
    | or q s =>
      simp only [code, Nat.pair_eq_pair, true_and] at h
      exact congrArg₂ Proposition.or (ihp h.1) (ihr h.2)
    | _ => simp [code, Nat.pair_eq_pair] at h
  | triangle d ps ih =>
    cases q with
    | atom _ | false | not _ | or _ _ => simp [code, Nat.pair_eq_pair] at h
    | triangle e qs =>
      simp only [code, Nat.pair_eq_pair, true_and] at h
      have he : d = e := Direction.code_injective h.1
      subst e
      congr
      funext i
      cases i
      exact ih PUnit.unit h.2

/-- Decidable membership means computability of the fixed codes of theorems. -/
def Logic.IsDecidable (L : Logic) : Prop :=
  Cslib.Decidability.TM2Decidable (· ∈ code '' L.theorems)

/-- Decidability of a property of extensions presented by a single added axiom. This differs
from decidability of the set of theorems of an extension. -/
def PropertyDecidable (L : Logic) (P : Set Logic) : Prop :=
  Cslib.Decidability.TM2Decidable fun n : ℕ => ∃ p : Formula, code p = n ∧ L.extend {p} ∈ P

end Cslib.Modal.Tense
