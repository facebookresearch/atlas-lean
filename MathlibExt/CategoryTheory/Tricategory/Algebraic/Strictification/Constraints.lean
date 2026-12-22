/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Strictification.Associations

/-!
# Constraint words between associations

These are words in both chosen directions of the associator and the two
unitors, identities, binary tensoring, and local composition. They are
retained as words: no equality of parallel constraint words is assumed.
Reversal changes the order of composition and exchanges each chosen
generator with its chosen reverse, as prescribed before Theorem 10.3.2.

The normalization below proves that every unit-aware binary association
admits such a comparison to the fixed standard association. Its only
equations of strings are the existing equations of `Quiver.Path`.
-/

@[expose] public section

namespace CategoryTheory.Gurski.StringStrictification

universe u v u' v'

variable {B : Type u} [Quiver.{v} B]

/-- The actual words in the chosen structural 2-cell directions. -/
inductive Constraint : ∀ {a b : B}, Term a b → Term a b → Type max u v
  /-- The ordinary identity on an associated string. -/
  | id {a b : B} (p : Term a b) : Constraint p p
  /-- Local composition, retaining both constituent words. -/
  | comp {a b : B} {p q r : Term a b}
      (η : Constraint p q) (θ : Constraint q r) : Constraint p r
  /-- The actual binary tensor of comparison words. -/
  | tensor {a b c : B} {p p' : Term a b} {q q' : Term b c}
      (η : Constraint p p') (θ : Constraint q q') :
      Constraint (.comp p q) (.comp p' q')
  /-- The chronological associator, the inverse of Gurski's displayed `a`. -/
  | associator {a b c d : B} (p : Term a b) (q : Term b c) (r : Term c d) :
      Constraint (.comp (.comp p q) r) (.comp p (.comp q r))
  /-- Gurski's displayed associator with its original chosen direction. -/
  | associatorInv {a b c d : B} (p : Term a b) (q : Term b c) (r : Term c d) :
      Constraint (.comp p (.comp q r)) (.comp (.comp p q) r)
  /-- Chronological initial-unit removal, Gurski's `r`. -/
  | leftUnitor {a b : B} (p : Term a b) : Constraint (.comp (.unit a) p) p
  /-- Its chosen reverse, Gurski's `r•`. -/
  | leftUnitorInv {a b : B} (p : Term a b) : Constraint p (.comp (.unit a) p)
  /-- Chronological final-unit removal, Gurski's `l`. -/
  | rightUnitor {a b : B} (p : Term a b) : Constraint (.comp p (.unit b)) p
  /-- Its chosen reverse. -/
  | rightUnitorInv {a b : B} (p : Term a b) : Constraint p (.comp p (.unit b))

namespace Constraint

open Quiver

variable {a b c d : B} {p q r : Term a b}

/-- Transport only genuine equality of dependent endpoint terms. -/
def cast {p' q' : Term a b} (h : p = p') (k : q = q')
    (η : Constraint p q) : Constraint p' q' := by
  subst p'
  subst q'
  exact η

@[simp] theorem cast_rfl (η : Constraint p q) : cast rfl rfl η = η := rfl

/-- Reversal keeps tensor order and reverses local-composition order. -/
def reverse : ∀ {a b : B} {p q : Term a b}, Constraint p q → Constraint q p
  | _, _, _, _, .id p => .id p
  | _, _, _, _, .comp η θ => .comp θ.reverse η.reverse
  | _, _, _, _, .tensor η θ => .tensor η.reverse θ.reverse
  | _, _, _, _, .associator p q r => .associatorInv p q r
  | _, _, _, _, .associatorInv p q r => .associator p q r
  | _, _, _, _, .leftUnitor p => .leftUnitorInv p
  | _, _, _, _, .leftUnitorInv p => .leftUnitor p
  | _, _, _, _, .rightUnitor p => .rightUnitorInv p
  | _, _, _, _, .rightUnitorInv p => .rightUnitor p

/-- No new reverse generator is selected by reversing twice. -/
@[simp] theorem reverse_reverse (η : Constraint p q) : η.reverse.reverse = η := by
  induction η with
  | id p => rfl
  | comp η θ ihη ihθ => simp [reverse, ihη, ihθ]
  | tensor η θ ihη ihθ => simp [reverse, ihη, ihθ]
  | associator p q r => rfl
  | associatorInv p q r => rfl
  | leftUnitor p => rfl
  | leftUnitorInv p => rfl
  | rightUnitor p => rfl
  | rightUnitorInv p => rfl

/-- A constraint word cannot reorder, delete, or duplicate a generating arrow. -/
theorem flatten_eq (η : Constraint p q) : p.flatten = q.flatten := by
  induction η with
  | id p => rfl
  | comp η θ ihη ihθ => exact ihη.trans ihθ
  | tensor η θ ihη ihθ => simp [Term.flatten, ihη, ihθ]
  | associator p q r => exact Path.comp_assoc _ _ _
  | associatorInv p q r => exact (Path.comp_assoc _ _ _).symm
  | leftUnitor p => simp [Term.flatten]
  | leftUnitorInv p => simp [Term.flatten]
  | rightUnitor p => rfl
  | rightUnitorInv p => rfl

/-- Count structural generators without imposing any relation on the word. -/
def steps : ∀ {a b : B} {p q : Term a b}, Constraint p q → Nat
  | _, _, _, _, .id _ => 0
  | _, _, _, _, .comp η θ => η.steps + θ.steps
  | _, _, _, _, .tensor η θ => η.steps + θ.steps
  | _, _, _, _, .associator _ _ _ => 1
  | _, _, _, _, .associatorInv _ _ _ => 1
  | _, _, _, _, .leftUnitor _ => 1
  | _, _, _, _, .leftUnitorInv _ => 1
  | _, _, _, _, .rightUnitor _ => 1
  | _, _, _, _, .rightUnitorInv _ => 1

/-- Reversal retains every chosen structural generator exactly once. -/
@[simp] theorem steps_reverse (η : Constraint p q) : η.reverse.steps = η.steps := by
  induction η with
  | id p => rfl
  | comp η θ ihη ihθ => simp [reverse, steps, ihη, ihθ, Nat.add_comm]
  | tensor η θ ihη ihθ => simp [reverse, steps, ihη, ihθ]
  | associator p q r => rfl
  | associatorInv p q r => rfl
  | leftUnitor p => rfl
  | leftUnitorInv p => rfl
  | rightUnitor p => rfl
  | rightUnitorInv p => rfl

/-- Lift a comparison through the fixed standard prefix association. -/
def liftPrefix : ∀ {a b c : B} (s : Word a b) {p q : Term b c},
    Constraint p q → Constraint (Term.standardAux s p) (Term.standardAux s q)
  | _, _, _, .nil, _, _, η =>
      cast (by simp only [Term.standardAux]) (by simp only [Term.standardAux]) η
  | _, _, _, .cons s f, _, _, η =>
      cast (by simp only [Term.standardAux]) (by simp only [Term.standardAux])
        (liftPrefix s (.tensor (.id (.atom f)) η))

/-- Prefixing does not replace a chosen reverse by a fresh one. -/
theorem prefix_reverse (s : Word a b) {p q : Term b c} (η : Constraint p q) :
    (liftPrefix s η).reverse = liftPrefix s η.reverse := by
  have reverseCast {x y : B} {p₀ q₀ p₁ q₁ : Term x y}
      (h : p₀ = p₁) (k : q₀ = q₁) (θ : Constraint p₀ q₀) :
      (cast h k θ).reverse = cast k h θ.reverse := by
    subst p₁
    subst q₁
    rfl
  induction s generalizing c with
  | nil => simp only [liftPrefix, reverseCast]
  | cons s f ih =>
      simp only [liftPrefix, reverseCast]
      rw [ih]
      rfl

/-- Move a final binary tensor through a standard prefix. -/
def standardAuxTensor : ∀ {a b c d : B} (s : Word a b) (p : Term b c) (q : Term c d),
    Constraint (.comp (Term.standardAux s p) q)
      (Term.standardAux s (.comp p q))
  | _, _, _, _, .nil, p, q => by
      simpa only [Term.standardAux] using Constraint.id (.comp p q)
  | _, _, _, _, .cons s f, p, q => by
      simpa only [Term.standardAux] using
        Constraint.comp (standardAuxTensor s (.comp (.atom f) p) q)
          (liftPrefix s (.associator (.atom f) p q))

/-- Compare a standard string followed by a final term to standard prefixing. -/
def standardPrefix : ∀ {a b c : B} (s : Word a b) (p : Term b c),
    Constraint (.comp (Term.standard s) p) (Term.standardAux s p)
  | _, _, _, .nil, p => by
      simpa only [Term.standard, Term.standardAux] using Constraint.leftUnitor p
  | _, _, _, .cons s f, p => by
      simpa only [Term.standard, Term.standardAux] using standardAuxTensor s (.atom f) p

/-- Compare the tensor of standard strings with standard concatenation.
The empty target uses the chosen final unitor; the empty source uses the
chosen initial unitor. These two cases are not identified. -/
def standardConcat (s : Word a b) : ∀ {c : B} (t : Word b c),
    Constraint (.comp (Term.standard s) (Term.standard t)) (Term.standard (s.comp t))
  | _, .nil => .rightUnitor (Term.standard s)
  | _, .cons t f =>
      cast rfl (by simp only [Path.comp_cons, Term.standard, Term.standardAux_comp])
        (standardPrefix s (Term.standard (t.cons f)))

/-- Every binary association, including arbitrary unit insertion, normalizes
by a concrete word of the original chosen constraints. -/
def normalize : ∀ {a b : B} (p : Term a b), Constraint p (Term.standard p.flatten)
  | _, _, .atom f => by
      simpa only [Term.flatten, Term.standard_singleton] using Constraint.id (.atom f)
  | _, _, .unit a => .id (.unit a)
  | _, _, .comp p q =>
      .comp (.tensor (normalize p) (normalize q)) (standardConcat p.flatten q.flatten)

/-- The chosen reverse of the normalization is retained as a word. -/
def denormalize (p : Term a b) : Constraint (Term.standard p.flatten) p :=
  (normalize p).reverse

@[simp] theorem denormalize_reverse (p : Term a b) :
    (denormalize p).reverse = normalize p := reverse_reverse _

/-- Changing an association's flattening proof changes no actual endpoints. -/
def normalizeAssociation {s : Word a b} (p : Association s) :
    Constraint p.val (Term.standard s) :=
  cast rfl (congrArg Term.standard p.property) (normalize p.val)

/-- A concrete comparison exists for every two associations of the same string. -/
def between {s : Word a b} (p q : Association s) : Constraint p.val q.val :=
  .comp (normalizeAssociation p) (normalizeAssociation q).reverse

/-- The canonical comparison between reversed endpoints uses the same words. -/
theorem between_reverse {s : Word a b} (p q : Association s) :
    (between p q).reverse = between q p := by simp [between, reverse]

/-- Unit insertion at the initial boundary has its own explicit comparison. -/
def removeInitialUnits : ∀ (n : Nat) (p : Term a b),
    Constraint (p.insertInitialUnits n) p
  | 0, p => .leftUnitor p
  | n + 1, p =>
      .comp (.associator (.unit a) (Term.unitCopies a n) p)
        (.comp (.leftUnitor (.comp (Term.unitCopies a n) p)) (removeInitialUnits n p))

/-- Unit insertion at the final boundary retains the opposite chosen unitor. -/
def removeFinalUnits : ∀ (p : Term a b) (n : Nat),
    Constraint (p.insertFinalUnits n) p
  | p, 0 => .rightUnitor p
  | p, n + 1 =>
      .comp (.associatorInv p (.unit b) (Term.unitCopies b n))
        (.comp (.tensor (.rightUnitor p) (.id (Term.unitCopies b n)))
          (removeFinalUnits p n))

end Constraint

end CategoryTheory.Gurski.StringStrictification

#print axioms CategoryTheory.Gurski.StringStrictification.Constraint.flatten_eq
#print axioms CategoryTheory.Gurski.StringStrictification.Constraint.normalize
#print axioms CategoryTheory.Gurski.StringStrictification.Constraint.between
