/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Hybrid

@[expose] public section

/-!
# Normal modal logics with the universal modality

The language is the nominal-free fragment of `Cslib.Modal.Hybrid.Formula`. The first box
uses the accessibility relation of a Kripke model; the second box ranges over its entire
carrier. `Ku` is the least normal logic with that universal modality, and `K4u` is the least
such logic containing the ordinary transitivity axiom at any single variable. We prove
leastness, soundness, and consistency, and show that the ordinary transitivity axiom
characterizes transitive frames. No completeness or complexity theorem is asserted.

## Sources

- Frank Wolter and Michael Zakharyaschev, *Undecidability of the unification and admissibility
  problems for modal and description logics*, arXiv:cs/0609052v1, §2, pp. 3–4.
-/

namespace Cslib.Modal.Universal

universe u w

/-- Two-box formulas with ordinary variables and no nominals. -/
abbrev Formula (Atom : Type u) := Hybrid.Formula Atom Empty

namespace Formula

variable {Atom : Type u}

/-- Universal necessity: truth at every world, irrespective of accessibility. -/
abbrev all (p : Formula Atom) : Formula Atom := .boxH p

/-- Universal possibility, dual to `all`. -/
abbrev some (p : Formula Atom) : Formula Atom := Hybrid.Formula.diaH p

/-- Distribution for the ordinary necessity operator. -/
def boxK (p q : Formula Atom) : Formula Atom :=
  .imp (.box (.imp p q)) (.imp (.box p) (.box q))

/-- Distribution for universal necessity. -/
def allK (p q : Formula Atom) : Formula Atom :=
  .imp (all (.imp p q)) (.imp (all p) (all q))

/-- Universal necessity implies truth at the current world. -/
def allT (p : Formula Atom) : Formula Atom := .imp (all p) p

/-- Positive introspection for universal necessity. -/
def allFour (p : Formula Atom) : Formula Atom := .imp (all p) (all (all p))

/-- Truth at one world implies that it is possible at every world. -/
def allFive (p : Formula Atom) : Formula Atom := .imp p (all (some p))

/-- Universal necessity implies ordinary necessity. -/
def allBox (p : Formula Atom) : Formula Atom := .imp (all p) (.box p)

/-- The ordinary transitivity axiom. -/
def boxFour (p : Formula Atom) : Formula Atom := .imp (.box p) (.box (.box p))

/-- Evaluate the Boolean skeleton of a formula. Ordinary atoms and entire boxed subformulas
are propositional inputs; repeated inputs are assigned the same truth value. -/
def booleanEval (v : Formula Atom → Prop) : Formula Atom → Prop
  | .atom a => v (.atom a)
  | .nominal i => i.elim
  | .bot => False
  | .imp p q => booleanEval v p → booleanEval v q
  | .box p => v (.box p)
  | .boxH p => v (.boxH p)

/-- The formula is true under every valuation of the inputs of its Boolean skeleton. -/
def Tautology (p : Formula Atom) : Prop := ∀ v, booleanEval v p

end Formula

open _root_.Cslib.Modal.Universal.Formula

variable {Atom : Type u} {World : Type w}

/-- Expand a Kripke model by a total second relation and the empty nominal valuation. -/
def toHybrid (M : KripkeModel World Atom) : Hybrid.Model World Atom Empty where
  frame := ⟨M.nonempty_world, M.rel, fun _ _ ↦ True⟩
  valuation := M.valuation
  name := Empty.elim

/-- Truth of a nominal-free formula in the total-second-relation expansion. -/
def Satisfies (M : KripkeModel World Atom) (x : World) (p : Formula Atom) : Prop :=
  (toHybrid M).Satisfies x p

/-- A formula is valid in a model if it holds at every world. -/
def Valid (M : KripkeModel World Atom) (p : Formula Atom) : Prop := ∀ x, Satisfies M x p

/-- A formula is valid on a frame if it is valid under every valuation of its variables. -/
def FrameValid (r : World → World → Prop) (p : Formula Atom) : Prop :=
  ∀ (hne : Nonempty World) (v : World → Atom → Prop), Valid ⟨hne, r, v⟩ p

/-- Ordinary necessity tests the worlds reached by the accessibility relation. -/
theorem satisfies_box (M : KripkeModel World Atom) (x : World) (p : Formula Atom) :
    Satisfies M x (.box p) ↔ ∀ y, M.rel x y → Satisfies M y p := Iff.rfl

/-- Universal necessity tests every world, even those not accessible from `x`. -/
theorem satisfies_all (M : KripkeModel World Atom) (x : World) (p : Formula Atom) :
    Satisfies M x (all p) ↔ ∀ y, Satisfies M y p :=
  (toHybrid M).satisfies_boxH_iff_of_total (fun _ _ ↦ trivial) x p

/-- Universal possibility holds exactly when there is a world satisfying the formula. -/
theorem satisfies_some (M : KripkeModel World Atom) (x : World) (p : Formula Atom) :
    Satisfies M x (some p) ↔ ∃ y, Satisfies M y p := by
  classical
  change (¬ Satisfies M x (all p.neg)) ↔ _
  rw [satisfies_all]
  change (¬ ∀ y, ¬ Satisfies M y p) ↔ _
  exact not_forall_not

/-- Ordinary modal truth is preserved by the embedding in the two-box language. -/
theorem satisfies_ofModal (M : KripkeModel World Atom) (x : World) (p : Modal.Formula Atom) :
    Satisfies M x (Hybrid.Formula.ofModal p) ↔ M.Satisfies x p :=
  (toHybrid M).satisfies_ofModal x p

/-- Replace each atom's valuation with the truth set of its assigned formula. -/
def revalue (M : KripkeModel World Atom) (σ : Atom → Formula Atom) : KripkeModel World Atom :=
  { M with valuation := fun x a ↦ Satisfies M x (σ a) }

/-- Uniform substitution preserves truth exactly under the induced valuation. -/
theorem satisfies_subst (M : KripkeModel World Atom) (σ : Atom → Formula Atom)
    (x : World) (p : Formula Atom) :
    Satisfies M x (p.subst σ) ↔ Satisfies (revalue M σ) x p :=
  (toHybrid M).satisfies_subst σ x p

private theorem booleanEval_truth (M : KripkeModel World Atom) (x : World) (p : Formula Atom) :
    booleanEval (Satisfies M x) p ↔ Satisfies M x p := by
  induction p with
  | atom _ => rfl
  | nominal i => exact i.elim
  | bot => rfl
  | imp p q ihp ihq =>
    change (booleanEval (Satisfies M x) p → booleanEval (Satisfies M x) q) ↔
      (Satisfies M x p → Satisfies M x q)
    rw [ihp, ihq]
  | box _ => rfl
  | boxH _ => rfl

/-- The propositional tautologies, the two distributions, the universal S5 and interaction
schemes, and `Λ`, closed under modus ponens, both necessitations and uniform substitution. -/
inductive Derivable (Λ : Set (Formula Atom)) : Formula Atom → Prop
  | tautology {p} : Tautology p → Derivable Λ p
  | k (p q) : Derivable Λ (boxK p q)
  | ku (p q) : Derivable Λ (allK p q)
  | t (p) : Derivable Λ (allT p)
  | four (p) : Derivable Λ (allFour p)
  | five (p) : Derivable Λ (allFive p)
  | interaction (p) : Derivable Λ (allBox p)
  | extra {p} : p ∈ Λ → Derivable Λ p
  | mp {p q} : Derivable Λ (.imp p q) → Derivable Λ p → Derivable Λ q
  | nec {p} : Derivable Λ p → Derivable Λ (.box p)
  | necAll {p} : Derivable Λ p → Derivable Λ (all p)
  | subst (σ : Atom → Formula Atom) {p} : Derivable Λ p → Derivable Λ (p.subst σ)

/-- A normal modal logic with the universal modality is a set containing all the required
schemes and closed under the three rules, counting the two necessitations as one rule family.
When there are two distinct atoms, it suffices to include the six axioms on those atoms:
`IsNormal.of_variable_axioms` derives the schemes by substitution. -/
structure IsNormal (L : Set (Formula Atom)) : Prop where
  /-- Every propositional tautology belongs to `L`. -/
  tautology : ∀ {p}, Tautology p → p ∈ L
  /-- Ordinary distribution. -/
  k : ∀ p q, boxK p q ∈ L
  /-- Universal distribution. -/
  ku : ∀ p q, allK p q ∈ L
  /-- Reflexivity for the universal box. -/
  t : ∀ p, allT p ∈ L
  /-- Positive introspection for the universal box. -/
  four : ∀ p, allFour p ∈ L
  /-- Universal necessity of universal possibility from truth. -/
  five : ∀ p, allFive p ∈ L
  /-- Universal necessity implies ordinary necessity. -/
  interaction : ∀ p, allBox p ∈ L
  /-- Modus ponens. -/
  mp : ∀ {p q}, Hybrid.Formula.imp p q ∈ L → p ∈ L → q ∈ L
  /-- Ordinary necessitation. -/
  nec : ∀ {p}, p ∈ L → Hybrid.Formula.box p ∈ L
  /-- Universal necessitation. -/
  necAll : ∀ {p}, p ∈ L → all p ∈ L
  /-- Uniform substitution throughout both modalities. -/
  subst : ∀ (σ : Atom → Formula Atom) {p}, p ∈ L → p.subst σ ∈ L

/-- The variable axioms of the usual presentation generate all six schemes under uniform
substitution. The two variables must be distinct so that the two distribution inputs can
be substituted independently. -/
theorem IsNormal.of_variable_axioms {L : Set (Formula Atom)} {a b : Atom} (hab : a ≠ b)
    (htaut : ∀ {p}, Tautology p → p ∈ L)
    (hk : boxK (.atom a) (.atom b) ∈ L) (hku : allK (.atom a) (.atom b) ∈ L)
    (ht : allT (.atom a) ∈ L) (hfour : allFour (.atom a) ∈ L)
    (hfive : allFive (.atom a) ∈ L) (hinteraction : allBox (.atom a) ∈ L)
    (hmp : ∀ {p q}, Hybrid.Formula.imp p q ∈ L → p ∈ L → q ∈ L)
    (hnec : ∀ {p}, p ∈ L → Hybrid.Formula.box p ∈ L)
    (hnecAll : ∀ {p}, p ∈ L → all p ∈ L)
    (hsubst : ∀ (σ : Atom → Formula Atom) {p}, p ∈ L → p.subst σ ∈ L) : IsNormal L := by
  classical
  let σ (p q : Formula Atom) (x : Atom) := if x = a then p else q
  have ha (p q : Formula Atom) : σ p q a = p := ite_eq_left rfl
  have hb (p q : Formula Atom) : σ p q b = q := ite_eq_right hab.symm
  refine ⟨htaut, ?_, ?_, ?_, ?_, ?_, ?_, hmp, hnec, hnecAll, hsubst⟩
  · intro p q
    have h := hsubst (σ p q) hk
    change boxK (σ p q a) (σ p q b) ∈ L at h
    simpa only [ha, hb] using h
  · intro p q
    have h := hsubst (σ p q) hku
    change allK (σ p q a) (σ p q b) ∈ L at h
    simpa only [ha, hb] using h
  · exact fun p ↦ hsubst (fun _ ↦ p) ht
  · exact fun p ↦ hsubst (fun _ ↦ p) hfour
  · exact fun p ↦ hsubst (fun _ ↦ p) hfive
  · exact fun p ↦ hsubst (fun _ ↦ p) hinteraction

namespace Derivable

variable {Λ : Set (Formula Atom)} {p : Formula Atom}

/-- The derivable formulas form a normal modal logic with the universal modality. -/
theorem isNormal (Λ : Set (Formula Atom)) : IsNormal {p | Derivable Λ p} where
  tautology := Derivable.tautology
  k := Derivable.k
  ku := Derivable.ku
  t := Derivable.t
  four := Derivable.four
  five := Derivable.five
  interaction := Derivable.interaction
  mp := Derivable.mp
  nec := Derivable.nec
  necAll := Derivable.necAll
  subst := Derivable.subst

/-- Any normal logic containing the extra axioms contains all derivable formulas. -/
theorem least {L : Set (Formula Atom)} (hL : IsNormal L) (hΛ : Λ ⊆ L)
    (hp : Derivable Λ p) : p ∈ L := by
  induction hp with
  | tautology h => exact hL.tautology h
  | k p q => exact hL.k p q
  | ku p q => exact hL.ku p q
  | t p => exact hL.t p
  | four p => exact hL.four p
  | five p => exact hL.five p
  | interaction p => exact hL.interaction p
  | extra h => exact hΛ h
  | mp _ _ ih₁ ih₂ => exact hL.mp ih₁ ih₂
  | nec _ ih => exact hL.nec ih
  | necAll _ ih => exact hL.necAll ih
  | subst σ _ ih => exact hL.subst σ ih

/-- Frame soundness requires each extra axiom under every valuation, because substitution
changes the valuation while leaving the accessibility relation fixed. -/
theorem sound (hp : Derivable Λ p) (r : World → World → Prop)
    (hΛ : ∀ q ∈ Λ, FrameValid r q) : FrameValid r p := by
  induction hp with
  | tautology h => exact fun hn v x ↦ (booleanEval_truth ⟨hn, r, v⟩ x _).mp (h _)
  | k _ _ => exact fun _ _ _ hpq hp y hxy ↦ hpq y hxy (hp y hxy)
  | ku _ _ => exact fun _ _ _ hpq hp y _ ↦ hpq y trivial (hp y trivial)
  | t _ => exact fun _ _ x h ↦ h x trivial
  | four _ => exact fun _ _ _ h _ _ z _ ↦ h z trivial
  | five p =>
    intro hn v x hx y _
    exact (satisfies_some ⟨hn, r, v⟩ y p).mpr ⟨x, hx⟩
  | interaction _ => exact fun _ _ _ hp y _ ↦ hp y trivial
  | extra h => exact hΛ _ h
  | mp _ _ ih₁ ih₂ => exact fun hn v x ↦ ih₁ hn v x (ih₂ hn v x)
  | nec _ ih => exact fun hn v _ y _ ↦ ih hn v y
  | necAll _ ih => exact fun hn v _ y _ ↦ ih hn v y
  | subst σ _ ih =>
    intro hn v x
    let M : KripkeModel World Atom := ⟨hn, r, v⟩
    exact (satisfies_subst M σ x _).mpr (ih hn (revalue M σ).valuation x)

end Derivable

/-- The least normal modal logic with the universal modality. -/
def Ku (Atom : Type u) : Set (Formula Atom) := {p | Derivable ∅ p}

/-- `K4u` is the least normal extension containing every ordinary transitivity instance.
By `K4u.least_of_atom`, one instance on a variable already suffices. -/
def K4u (Atom : Type u) : Set (Formula Atom) := {p | Derivable (Set.range boxFour) p}

/-- `Ku` satisfies the defining axioms and closure rules of a normal logic. -/
theorem Ku.isNormal (Atom : Type u) : IsNormal (Ku Atom) := Derivable.isNormal _

/-- Adding ordinary transitivity preserves normality. -/
theorem K4u.isNormal (Atom : Type u) : IsNormal (K4u Atom) := Derivable.isNormal _

/-- Every normal logic with universal necessity contains `Ku`. -/
theorem Ku.least {L : Set (Formula Atom)} (hL : IsNormal L) : Ku Atom ⊆ L :=
  fun _ hp ↦ Derivable.least hL (Set.empty_subset _) hp

/-- `K4u` contains every substitution instance of the ordinary transitivity axiom. -/
theorem K4u.boxFour_mem (p : Formula Atom) : boxFour p ∈ K4u Atom :=
  Derivable.extra ⟨p, rfl⟩

/-- A normal logic containing the whole ordinary transitivity scheme contains `K4u`. -/
theorem K4u.least {L : Set (Formula Atom)} (hL : IsNormal L)
    (h₄ : ∀ p, boxFour p ∈ L) : K4u Atom ⊆ L :=
  fun _ hp ↦ Derivable.least hL (by rintro _ ⟨p, rfl⟩; exact h₄ p) hp

/-- A normal logic containing the transitivity axiom on just one variable contains `K4u`. -/
theorem K4u.least_of_atom {L : Set (Formula Atom)} (hL : IsNormal L) (a : Atom)
    (h₄ : boxFour (.atom a) ∈ L) : K4u Atom ⊆ L :=
  K4u.least hL fun p ↦ hL.subst (fun _ ↦ p) h₄

/-- Every theorem of the minimal logic remains derivable after adding transitivity. -/
theorem Ku.subset_K4u : Ku Atom ⊆ K4u Atom := Ku.least (K4u.isNormal Atom)

/-- All instances of the ordinary transitivity axiom are valid on a transitive frame. -/
theorem frameValid_boxFour {r : World → World → Prop} (hr : IsTrans World r)
    (p : Formula Atom) : FrameValid r (boxFour p) :=
  fun _ _ _ hp y hxy z hyz ↦ hp z (hr.trans _ y z hxy hyz)

/-- Validity of the ordinary transitivity axiom on a single variable characterizes transitivity. -/
theorem frameValid_boxFour_atom_iff {r : World → World → Prop} (a : Atom) :
    FrameValid r (boxFour (.atom a)) ↔ IsTrans World r := by
  constructor
  · intro h
    refine ⟨fun x y z hxy hyz ↦ ?_⟩
    exact h ⟨x⟩ (fun v _ ↦ r x v) x (fun _ hv ↦ hv) y hxy z hyz
  · intro hr
    exact frameValid_boxFour hr (.atom a)

/-- Theorems of `Ku` are valid under every valuation on every frame. -/
theorem Ku.sound {p : Formula Atom} (hp : p ∈ Ku Atom) (r : World → World → Prop) :
    FrameValid r p :=
  Derivable.sound hp r (by intro _ h; exact False.elim h)

/-- Theorems of `K4u` are valid under every valuation on every transitive frame. -/
theorem K4u.sound {p : Formula Atom} (hp : p ∈ K4u Atom) {r : World → World → Prop}
    (hr : IsTrans World r) : FrameValid r p :=
  Derivable.sound hp r (by rintro _ ⟨q, rfl⟩; exact frameValid_boxFour hr q)

/-- `Ku` is consistent: falsity is not valid even on a one-world frame. -/
theorem Ku.not_bot_mem (Atom : Type u) : (Hybrid.Formula.bot : Formula Atom) ∉ Ku Atom :=
  fun h ↦ Ku.sound h (fun _ _ : Unit ↦ False) ⟨()⟩ (fun _ _ ↦ False) ()

/-- `K4u` is consistent: the same one-world countermodel to falsity is transitive. -/
theorem K4u.not_bot_mem (Atom : Type u) : (Hybrid.Formula.bot : Formula Atom) ∉ K4u Atom :=
  fun h ↦ K4u.sound h (r := fun _ _ : Unit ↦ False) ⟨fun _ _ _ hab _ ↦ hab.elim⟩
    ⟨()⟩ (fun _ _ ↦ False) ()

end Cslib.Modal.Universal
