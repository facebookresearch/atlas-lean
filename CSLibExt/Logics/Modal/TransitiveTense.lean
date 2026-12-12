/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.Modal.ModalProducts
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
  /-- Follow the relation from the current world to a successor. -/
  | future
  /-- Follow the converse relation to a predecessor. -/
  | past
  deriving DecidableEq

/-- Two unary modal operators in CSLib's modal signature. -/
abbrev Signature := PFunctor.linear.{0, 0} Direction

/-- The existing indexed unary modal syntax with two operators and countably many atoms. -/
abbrev Formula := ModalProducts.Formula Direction ℕ

/-- CSLib takes the diamond as primitive, so possibility is a unary modal application. -/
abbrev dia (d : Direction) (p : Formula) : Formula := Cslib.Logic.HasDynamicDiamond.dynDiamond d p

/-- CSLib abbreviates necessity by `¬◇¬`. The deductive calculus also includes the converse
scheme, so it presents the normal tense logic even though the source takes boxes as primitive. -/
abbrev box (d : Direction) (p : Formula) : Formula := Cslib.Logic.HasDynamicBox.dynBox d p

/-- Simultaneously replace every propositional atom using the existing indexed substitution. -/
abbrev substitute (σ : ℕ → Formula) : Formula → Formula := ModalProducts.substitute σ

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

/-- Duality for the primitive diamond: `◇p ↔ ¬□¬p` in either direction. The forward
abbreviation `□p := ¬◇¬p` alone does not impose this scheme in the deduction system. -/
def axiomDuality (d : Direction) (p : Formula) : Formula :=
  (dia d p).iff (.not (box d (.not p)))

/-- A normal bimodal theory with propositional tautologies, K, duality, both converse axioms,
modus ponens, necessitation and uniform substitution. -/
structure Logic where
  /-- The set of theorems. -/
  theorems : Set Formula
  /-- Every tautology of the propositional skeleton is a theorem. -/
  tautology : ∀ {p}, IsTautology p → p ∈ theorems
  /-- The distribution scheme K is a theorem for either box. -/
  normal : ∀ d p q, axiomK d p q ∈ theorems
  /-- The diamond and box satisfy duality in both directions. -/
  duality : ∀ d p, axiomDuality d p ∈ theorems
  /-- A future successor can look back at the current world. -/
  converseFuture : ∀ p, axiomConverseFuture p ∈ theorems
  /-- A past predecessor can look forward at the current world. -/
  conversePast : ∀ p, axiomConversePast p ∈ theorems
  /-- From a theorem and an implication from it, infer the consequent. -/
  modusPonens : ∀ {p q}, p ∈ theorems → p.imp q ∈ theorems → q ∈ theorems
  /-- Necessitate a theorem using either box. -/
  necessitate : ∀ d {p}, p ∈ theorems → box d p ∈ theorems
  /-- Uniform substitution in a theorem yields another theorem. -/
  substitution : ∀ σ {p}, p ∈ theorems → substitute σ p ∈ theorems

/-- Derivability from additional axioms by exactly the rules of a normal tense theory. -/
inductive Derivable (A : Set Formula) : Formula → Prop where
  /-- Use one of the additional axioms. -/
  | axiom {p : Formula} : p ∈ A → Derivable A p
  /-- Use a propositional tautology. -/
  | tautology {p : Formula} : IsTautology p → Derivable A p
  /-- Apply the K scheme for one direction. -/
  | normal (d : Direction) (p q : Formula) : Derivable A (axiomK d p q)
  /-- Apply the duality scheme for one direction. -/
  | duality (d : Direction) (p : Formula) : Derivable A (axiomDuality d p)
  /-- Apply the future-to-past converse scheme. -/
  | converseFuture (p : Formula) : Derivable A (axiomConverseFuture p)
  /-- Apply the past-to-future converse scheme. -/
  | conversePast (p : Formula) : Derivable A (axiomConversePast p)
  /-- Apply modus ponens. -/
  | modusPonens {p q : Formula} : Derivable A p → Derivable A (p.imp q) → Derivable A q
  /-- Necessitate a derivable formula in either direction. -/
  | necessitate (d : Direction) {p : Formula} : Derivable A p → Derivable A (box d p)
  /-- Uniformly substitute formulas for the atoms. -/
  | substitution (σ : ℕ → Formula) {p : Formula} : Derivable A p → Derivable A (substitute σ p)

/-- The least tense logic containing the given axioms. -/
def generated (A : Set Formula) : Logic where
  theorems := {p | Derivable A p}
  tautology := Derivable.tautology
  normal := Derivable.normal
  duality := Derivable.duality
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
  | duality d p => exact L.duality d p
  | converseFuture p => exact L.converseFuture p
  | conversePast p => exact L.conversePast p
  | modusPonens _ _ hp hi => exact L.modusPonens hp hi
  | necessitate d _ hp => exact L.necessitate d hp
  | substitution σ _ hp => exact L.substitution σ hp

/-- In a normal tense logic no direction has a possible witness for falsity. -/
theorem Logic.not_dia_false (L : Logic) (d : Direction) :
    (.not (dia d .false) : Formula) ∈ L.theorems := by
  have ht : (.not .false : Formula) ∈ L.theorems :=
    L.tautology (fun _ h => h)
  have hb : box d (.not .false) ∈ L.theorems := L.necessitate d ht
  have hstep : ((box d (.not .false)).imp
      ((axiomDuality d .false).imp (.not (dia d .false)))) ∈ L.theorems := by
    apply L.tautology
    intro ν
    let b := booleanEval ν (box d (.not .false))
    let e := booleanEval ν (dia d .false)
    change ¬b ∨ ¬(¬(¬(¬e ∨ ¬b) ∨ ¬(¬¬b ∨ e))) ∨ ¬e
    tauto
  exact L.modusPonens (L.duality d .false) (L.modusPonens hb hstep)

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

/-- The logics whose sets of theorems contain the theorems of `L`. -/
def Logic.normalExtensions (L : Logic) : Set Logic := {K | L.theorems ⊆ K.theorems}

/-- A logic is consistent if it does not prove falsity. -/
def Logic.IsConsistent (L : Logic) : Prop := (⊥ : Formula) ∉ L.theorems

/-- One relation presents the future edges of a nonempty Kripke frame. A valuation turns it
into an ordinary `Cslib.Modal.KripkeModel`. -/
structure KripkeFrame where
  /-- The carrier of worlds. -/
  World : Type u
  /-- Frames in the frame classes under discussion have at least one world. -/
  nonempty : Nonempty World
  /-- The future accessibility relation; the past accessibility is its converse. -/
  rel : World → World → Prop

/-- Equip a tense frame with any valuation of its propositional atoms. -/
def KripkeFrame.asModel (F : KripkeFrame.{u}) (V : F.World → ℕ → Prop) :
    Cslib.Modal.KripkeModel F.World ℕ := ⟨F.nonempty, F.rel, V⟩

/-- Interpret the future along `R` and the past along its converse. -/
def directionRel {W : Type u} (R : W → W → Prop) : Direction → W → W → Prop
  | .future => R
  | .past => flip R

/-- The CSLib frame and valuation induced by a single relation. -/
def model {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop) : Model W Signature ℕ where
  toFrame := Cslib.Frame.ofRelations (directionRel R)
  v := V

/-- Read an existing Kripke model along its given relation in the future and along the
converse in the past, keeping the model's atom valuation. -/
def ofKripkeModel {W : Type u} (M : Cslib.Modal.KripkeModel W ℕ) : Model W Signature ℕ :=
  model M.rel M.valuation

/-- An existential witness for the diamond follows the requested direction. -/
theorem satisfies_dia {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop)
    (w : W) (d : Direction) (p : Formula) :
    Satisfies (model R V) w (dia d p) ↔ ∃ v, directionRel R d w v ∧ Satisfies (model R V) v p := by
  refine Satisfies.dynDiamond_iff_exists.trans (exists_congr fun v => ?_)
  exact and_congr (Cslib.Frame.ofRelations_diagonal_iff (τ := Signature) (directionRel R) d w v)
    Iff.rfl

/-- A box checks all worlds in the indicated direction. -/
theorem satisfies_box {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop)
    (w : W) (d : Direction) (p : Formula) :
    Satisfies (model R V) w (box d p) ↔ ∀ v, directionRel R d w v → Satisfies (model R V) v p := by
  refine Satisfies.dynBox_iff_forall.trans (forall_congr' fun v => ?_)
  exact imp_congr_left
    (Cslib.Frame.ofRelations_diagonal_iff (τ := Signature) (directionRel R) d w v)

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

/-- Validity on a bare relation at every world under every atom valuation, with the past
interpreted along the converse. Unlike `KripkeFrame.Valid`, this permits an empty carrier. -/
def Valid {W : Type u} (R : W → W → Prop) (p : Formula) : Prop :=
  ∀ (V : W → ℕ → Prop) (w : W), Satisfies (model R V) w p

/-- Frame validity is truth at every world in every Kripke model with this frame. -/
def KripkeFrame.Valid (F : KripkeFrame.{u}) (p : Formula) : Prop :=
  ∀ (V : F.World → ℕ → Prop) (w : F.World), Satisfies (ofKripkeModel (F.asModel V)) w p

/-- On a nonempty frame, passing through its Kripke models gives the same validity predicate. -/
theorem KripkeFrame.valid_iff (F : KripkeFrame.{u}) (p : Formula) :
    F.Valid p ↔ Cslib.Modal.Tense.Valid F.rel p := Iff.rfl

private theorem converseRelations {W : Type u} (R : W → W → Prop) (V : W → ℕ → Prop) :
    (model R V).toFrame.DiagonalInverse Direction.future Direction.past :=
  ⟨fun _ _ => Iff.rfl⟩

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
  | duality d p =>
    intro V w
    classical
    apply Satisfies.iff_iff_iff.mpr
    change Satisfies (model R V) w (dia d p) ↔ ¬Satisfies (model R V) w (box d (.not p))
    rw [satisfies_dia, satisfies_box]
    constructor
    · rintro ⟨v, hv, hp⟩ hn
      exact hn v hv hp
    · intro hn
      by_contra he
      exact hn fun v hv hp => he ⟨v, hv, hp⟩
  | converseFuture p =>
    intro V w
    let _ := converseRelations R V
    exact Satisfies.dynBox_dynDiamond_diagonalInverse₁ (m := model R V)
      (op₁ := Direction.future) (op₂ := Direction.past)
  | conversePast p =>
    intro V w
    let _ := converseRelations R V
    exact Satisfies.dynBox_dynDiamond_diagonalInverse₂ (m := model R V)
      (op₁ := Direction.future) (op₂ := Direction.past)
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
  let _ : (model R V).toFrame.Trans Direction.future := ⟨fun _ _ i _ h₁ h₂ => by
    cases i
    exact hR h₁ h₂⟩
  exact Satisfies.four (model R V).toFrame (fun _ => dia .future p) (fun _ => p)
    PUnit.unit rfl (v := V) (w := w)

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
def frameTheory (K : Set (KripkeFrame.{u})) : Set Formula := {p | ∀ F ∈ K, F.Valid p}

/-- The Kripke frames validating all theorems of a logic. -/
def validatingFrames (L : Logic) : Set (KripkeFrame.{u}) :=
  {F | ∀ p ∈ L.theorems, F.Valid p}

/-- A logic is Kripke complete in universe `u` if its theorems are exactly the formulas
valid in all its validating frames with worlds in `Type u`. -/
def Logic.KripkeComplete (L : Logic) : Prop :=
  L.theorems = frameTheory (validatingFrames.{u} L)

/-- A logic has the finite model property in universe `u` when its finite validating frames
with worlds in `Type u` determine its theorems. -/
def Logic.FiniteModelProperty (L : Logic) : Prop :=
  L.theorems = frameTheory {F : KripkeFrame.{u} | F ∈ validatingFrames L ∧ Finite F.World}

/-- A logic is tabular in universe `u` if its theorems are exactly the formulas valid on
one finite frame with worlds in `Type u`. -/
def Logic.Tabular (L : Logic) : Prop :=
  ∃ F : KripkeFrame.{u}, Finite F.World ∧ L.theorems = {p | F.Valid p}

/-- A logic is first-order definable in universe `u` when some first-order definable class
of frames with worlds in `Type u` determines its theorems. This need not be the class of all
validating frames. -/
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
abbrev conjoin (ps : List Formula) : Formula := Cslib.Logic.finiteAnd ps

/-- A set is consistent relative to a logic when no finite list from it proves falsity. -/
def Logic.IsConsistentSet (L : Logic) (X : Set Formula) : Prop :=
  ∀ ps : List Formula, (∀ p ∈ ps, p ∈ X) → (conjoin ps).imp (⊥ : Formula) ∉ L.theorems

/-- Worlds in the canonical frame are inclusion-maximal consistent sets. -/
abbrev CanonicalWorld (L : Logic) :=
  {X : Set Formula // L.IsConsistentSet X ∧ ∀ Y, X ⊆ Y → L.IsConsistentSet Y → Y = X}

/-- A canonical successor `y` contains `p` for every future necessity `□p` in `x`.
The past relation is the converse, not a second collection of successor requirements. -/
def canonicalRel (L : Logic) (x y : CanonicalWorld L) : Prop :=
  ∀ p, box .future p ∈ x.val → p ∈ y.val

/-- A logic is canonical when its theorems are exactly the formulas valid on its canonical
frame under every valuation. This equality also allows the empty canonical frame of an
inconsistent logic. -/
def Logic.IsCanonical (L : Logic) : Prop := L.theorems = {p | Valid (canonicalRel L) p}

/-- A fixed enumeration of the two modalities. -/
def Direction.code : Direction → ℕ
  | .future => 0
  | .past => 1

private theorem Direction.code_injective : Function.Injective Direction.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Direction.code]

/-- A fixed structural code with disjoint tags for atoms, falsity, negation, disjunction,
and a unary modal application. Its encoding computes by recursion on the formula. To check
whether a natural number is in the range, unpair its tag and payload and recursively check
its subcodes, rejecting the wrong tags, a nonzero falsity payload, or an unknown direction. -/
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

/-- A machine decides theorem membership if it accepts exactly the fixed syntactic codes
of theorems, rejecting non-theorems and malformed codes. -/
def Logic.IsDecidable (L : Logic) : Prop :=
  Cslib.Decidability.TM2Decidable (· ∈ code '' L.theorems)

/-- The accepted codes are exactly the single axioms whose extensions of `L` have property `P`.
Malformed codes are rejected. This asks about the extension as a logic, not membership in
its set of theorems. -/
def PropertyDecidable (L : Logic) (P : Set Logic) : Prop :=
  Cslib.Decidability.TM2Decidable fun n : ℕ => ∃ p : Formula, code p = n ∧ L.extend {p} ∈ P

end Cslib.Modal.Tense
