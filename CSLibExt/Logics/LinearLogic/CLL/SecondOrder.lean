/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Cslib/Logics/LinearLogic/CLL/Basic.lean` (CSLib):
Copyright (c) 2025 Fabrizio Montesi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Montesi
-/
module

public import Cslib.Logics.LinearLogic.CLL.Basic

/-!
# Second-order propositions of classical linear logic

The propositions of classical linear logic with second-order quantifiers, as in Wadler's
*Propositions as Sessions* (ICFP 2012), Section 2. They extend the propositions of the cslib
carrier `Cslib.Logic.CLL.Proposition` (atoms and their duals, units, multiplicatives, additives
and exponentials) by propositional variables `X`, their duals `X⊥`, and the quantifiers `∃X.B` and
`∀X.B`, which bind `X` in `B`.

Propositional variables are de Bruijn indices: under `k` enclosing quantifiers, `tvar i` with
`i < k` refers to the `i`-th binder counting from zero at the innermost, and `tvarDual i` is its
dual, which is part of the syntax. If `i ≥ k`, the occurrence is free relative to this formula,
with index `i - k`. The atoms of the cslib carrier stay free names that no quantifier binds.

Duality (`SOProposition.dual`) extends the cslib clauses by `(X)⊥ = X⊥`, `(X⊥)⊥ = X` and
`(∃X.B)⊥ = ∀X.B⊥`, and it is an involution (`dual_dual`). Substitution `B{A/X}` (`subst`, and
`substAt` at a depth under binders) replaces the variable by `A` and its dual by `A⊥`, so duality
preserves substitution, `B{A/X}⊥ = B⊥{A/X}` (`substAt_dual`). `liftAt` shifts the free variables
at or above a cutoff; substitution lifts `A` under each binder, so no variable of `A` is captured,
and lifting and substitution satisfy the usual de Bruijn commutation laws.

The cslib carrier embeds by `ofCLL`, which is injective and commutes with duality. Its image is
exactly the propositions without variables or quantifiers (`isCLL_iff`), and lifting and
substitution fix them. The cslib carrier itself is unchanged.

## References

* P. Wadler, *Propositions as Sessions*, ICFP 2012, Section 2 (propositions, duality and
  substitution).
* J.-Y. Girard, *Linear logic*, Theoretical Computer Science 50, 1987.
-/

@[expose] public section

universe u

namespace Cslib.Logic.CLL.SecondOrder

/-- Second-order propositions of classical linear logic, with de Bruijn propositional
variables. -/
inductive SOProposition (Atom : Type u) : Type u where
  /-- An atom of the cslib carrier: a free name that no quantifier binds. -/
  | atom (x : Atom)
  /-- The dual of an atom. -/
  | atomDual (x : Atom)
  /-- A propositional variable as a de Bruijn index. Under `k` enclosing quantifiers, index
  `i < k` refers to the `i`-th binder counting from zero at the innermost; if `i ≥ k`, the
  occurrence is free relative to this formula, with index `i - k`. -/
  | tvar (i : ℕ)
  /-- The dual of the propositional variable `tvar i`, under the same index convention. -/
  | tvarDual (i : ℕ)
  /-- The unit of `tensor`. -/
  | one
  /-- The unit of `oplus`. -/
  | zero
  /-- The unit of `with`. -/
  | top
  /-- The unit of `parr`. -/
  | bot
  /-- The multiplicative conjunction connective. -/
  | tensor (a b : SOProposition Atom)
  /-- The multiplicative disjunction connective. -/
  | parr (a b : SOProposition Atom)
  /-- The additive disjunction connective. -/
  | oplus (a b : SOProposition Atom)
  /-- The additive conjunction connective. -/
  | with (a b : SOProposition Atom)
  /-- The "of course" exponential. -/
  | bang (a : SOProposition Atom)
  /-- The "why not" exponential. -/
  | quest (a : SOProposition Atom)
  /-- The existential quantifier `∃X.b`, which binds index `0` in `b`. -/
  | ex (b : SOProposition Atom)
  /-- The universal quantifier `∀X.b`, which binds index `0` in `b`. -/
  | all (b : SOProposition Atom)
deriving DecidableEq

namespace SOProposition

/-- Duality: the cslib clauses, together with `(X)⊥ = X⊥`, `(X⊥)⊥ = X` and
`(∃X.B)⊥ = ∀X.B⊥`. -/
def dual {Atom : Type u} : SOProposition Atom → SOProposition Atom
  | atom x => atomDual x
  | atomDual x => atom x
  | tvar i => tvarDual i
  | tvarDual i => tvar i
  | one => bot
  | bot => one
  | zero => top
  | top => zero
  | tensor a b => parr a.dual b.dual
  | parr a b => tensor a.dual b.dual
  | oplus a b => .with a.dual b.dual
  | .with a b => oplus a.dual b.dual
  | bang a => quest a.dual
  | quest a => bang a.dual
  | ex b => all b.dual
  | all b => ex b.dual

/-- Lifting at cutoff `c`: every free propositional variable with index at least `c` moves up by
one, as when a new quantifier is placed at depth `c`. Under a quantifier the cutoff grows by
one. -/
def liftAt {Atom : Type u} (c : ℕ) : SOProposition Atom → SOProposition Atom
  | atom x => atom x
  | atomDual x => atomDual x
  | tvar i => tvar (if i < c then i else i + 1)
  | tvarDual i => tvarDual (if i < c then i else i + 1)
  | one => one
  | zero => zero
  | top => top
  | bot => bot
  | tensor a b => tensor (a.liftAt c) (b.liftAt c)
  | parr a b => parr (a.liftAt c) (b.liftAt c)
  | oplus a b => oplus (a.liftAt c) (b.liftAt c)
  | .with a b => .with (a.liftAt c) (b.liftAt c)
  | bang a => bang (a.liftAt c)
  | quest a => quest (a.liftAt c)
  | ex b => ex (b.liftAt (c + 1))
  | all b => all (b.liftAt (c + 1))

/-- Substitution at depth `c`: the variable `tvar c` becomes `A`, its dual `tvarDual c` becomes
`A.dual`, and the variables above `c` move down by one, as when the quantifier that binds
`tvar c` is removed. Under a quantifier the depth grows by one and `A` is lifted, so no variable
of `A` is captured. -/
def substAt {Atom : Type u} (c : ℕ) (b A : SOProposition Atom) : SOProposition Atom :=
  match b with
  | atom x => atom x
  | atomDual x => atomDual x
  | tvar i => if i = c then A else tvar (if i < c then i else i - 1)
  | tvarDual i => if i = c then A.dual else tvarDual (if i < c then i else i - 1)
  | one => one
  | zero => zero
  | top => top
  | bot => bot
  | tensor a b => tensor (a.substAt c A) (b.substAt c A)
  | parr a b => parr (a.substAt c A) (b.substAt c A)
  | oplus a b => oplus (a.substAt c A) (b.substAt c A)
  | .with a b => .with (a.substAt c A) (b.substAt c A)
  | bang a => bang (a.substAt c A)
  | quest a => quest (a.substAt c A)
  | ex b => ex (b.substAt (c + 1) (A.liftAt 0))
  | all b => all (b.substAt (c + 1) (A.liftAt 0))

/-- The substitution `B{A/X}` of the source: `b.subst A` is the body `b` of a quantifier `∃X.b`
or `∀X.b` with `A` for `X` and `A.dual` for `X⊥`. -/
def subst {Atom : Type u} (b A : SOProposition Atom) : SOProposition Atom :=
  b.substAt 0 A

/-- Whether the propositional variable at depth `c` occurs, as `tvar c` or `tvarDual c`; under
`k` quantifiers it has index `c + k`. -/
def occursFree {Atom : Type u} (c : ℕ) : SOProposition Atom → Bool
  | atom _ | atomDual _ | one | zero | top | bot => false
  | tvar i | tvarDual i => decide (i = c)
  | tensor a b | parr a b | oplus a b | .with a b => a.occursFree c || b.occursFree c
  | bang a | quest a => a.occursFree c
  | ex b | all b => b.occursFree (c + 1)

/-- The embedding of the cslib carrier: each connective goes to the connective of the same
name. -/
def ofCLL {Atom : Type u} : Cslib.Logic.CLL.Proposition Atom → SOProposition Atom
  | .atom x => atom x
  | .atomDual x => atomDual x
  | .one => one
  | .zero => zero
  | .top => top
  | .bot => bot
  | .tensor a b => tensor (ofCLL a) (ofCLL b)
  | .parr a b => parr (ofCLL a) (ofCLL b)
  | .oplus a b => oplus (ofCLL a) (ofCLL b)
  | .with a b => .with (ofCLL a) (ofCLL b)
  | .bang a => bang (ofCLL a)
  | .quest a => quest (ofCLL a)

/-- A proposition built from the connectives of the cslib carrier only, with no propositional
variable and no quantifier. -/
def IsCLL {Atom : Type u} : SOProposition Atom → Prop
  | atom _ | atomDual _ | one | zero | top | bot => True
  | tvar _ | tvarDual _ | ex _ | all _ => False
  | tensor a b | parr a b | oplus a b | .with a b => a.IsCLL ∧ b.IsCLL
  | bang a | quest a => a.IsCLL

/-- Whether a proposition is a "why not" proposition `ʔa`. -/
def isQuest {Atom : Type u} : SOProposition Atom → Bool
  | quest _ => true
  | _ => false

/-- Duality is an involution. -/
@[simp]
theorem dual_dual {Atom : Type u} (a : SOProposition Atom) : a.dual.dual = a := by
  induction a <;> simp_all [dual]

/-- Duality is injective. -/
@[simp]
theorem dual_inj {Atom : Type u} (a b : SOProposition Atom) : a.dual = b.dual ↔ a = b := by
  constructor
  · intro h
    simpa using congrArg dual h
  · rintro rfl
    rfl

/-- Lifting commutes with duality. -/
theorem liftAt_dual {Atom : Type u} (c : ℕ) (b : SOProposition Atom) :
    b.dual.liftAt c = (b.liftAt c).dual := by
  induction b generalizing c <;> simp_all [dual, liftAt]

/-- Duality preserves substitution, `B{A/X}⊥ = B⊥{A/X}` (Wadler, Section 2), at every
depth. -/
theorem substAt_dual {Atom : Type u} (c : ℕ) (b A : SOProposition Atom) :
    (b.substAt c A).dual = b.dual.substAt c A := by
  induction b generalizing c A with
  | tvar i => by_cases h : i = c <;> simp [substAt, dual, h]
  | tvarDual i => by_cases h : i = c <;> simp [substAt, dual, h]
  | _ => simp_all [substAt, dual]

/-- Substituting at the cutoff of a lift undoes the lift. -/
@[simp]
theorem substAt_liftAt {Atom : Type u} (c : ℕ) (A b : SOProposition Atom) :
    (b.liftAt c).substAt c A = b := by
  induction b generalizing c A with
  | tvar i =>
    by_cases h : i < c
    · simp [liftAt, substAt, h, h.ne]
    · simp [liftAt, substAt, h, show i + 1 ≠ c by omega, show ¬ i + 1 < c by omega]
  | tvarDual i =>
    by_cases h : i < c
    · simp [liftAt, substAt, h, h.ne]
    · simp [liftAt, substAt, h, show i + 1 ≠ c by omega, show ¬ i + 1 < c by omega]
  | _ => simp_all [liftAt, substAt]

/-- For `c ≤ d`, two lifts commute, the higher cutoff moving up by one. -/
theorem liftAt_liftAt_of_le {Atom : Type u} {c d : ℕ} (h : c ≤ d) (b : SOProposition Atom) :
    (b.liftAt d).liftAt c = (b.liftAt c).liftAt (d + 1) := by
  induction b generalizing c d with
  | tvar i => simp only [liftAt, tvar.injEq]; split_ifs <;> omega
  | tvarDual i => simp only [liftAt, tvarDual.injEq]; split_ifs <;> omega
  | ex b ih =>
    simp only [liftAt]
    rw [ih (c := c + 1) (d := d + 1) (Nat.add_le_add_right h 1)]
  | all b ih =>
    simp only [liftAt]
    rw [ih (c := c + 1) (d := d + 1) (Nat.add_le_add_right h 1)]
  | _ => simp_all [liftAt]

/-- For `c ≤ d`, including equal cutoffs, substituting `A` at `d` and then lifting at `c`
equals lifting the body at `c` and substituting `A.liftAt c` at `d + 1`. -/
theorem liftAt_substAt_of_le {Atom : Type u} {c d : ℕ} (h : c ≤ d) (b A : SOProposition Atom) :
    (b.substAt d A).liftAt c = (b.liftAt c).substAt (d + 1) (A.liftAt c) := by
  induction b generalizing c d A with
  | tvar i =>
    have hl : ∀ (P : Prop) (inst : Decidable P) (x y : SOProposition Atom),
        (@ite _ P inst x y).liftAt c = @ite _ P inst (x.liftAt c) (y.liftAt c) := by
      intro P inst x y; cases inst <;> rfl
    simp only [substAt, liftAt, hl]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  | tvarDual i =>
    have hl : ∀ (P : Prop) (inst : Decidable P) (x y : SOProposition Atom),
        (@ite _ P inst x y).liftAt c = @ite _ P inst (x.liftAt c) (y.liftAt c) := by
      intro P inst x y; cases inst <;> rfl
    simp only [substAt, liftAt, hl, liftAt_dual]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  | ex b ih =>
    simp only [substAt, liftAt]
    rw [ih (c := c + 1) (d := d + 1) (A := A.liftAt 0) (Nat.add_le_add_right h 1),
      liftAt_liftAt_of_le (Nat.zero_le c) A]
  | all b ih =>
    simp only [substAt, liftAt]
    rw [ih (c := c + 1) (d := d + 1) (A := A.liftAt 0) (Nat.add_le_add_right h 1),
      liftAt_liftAt_of_le (Nat.zero_le c) A]
  | _ => simp_all [substAt, liftAt]

/-- For `d ≤ c`, lifting the body at `c + 1` and then substituting `A.liftAt c` at `d`
equals substituting `A` at `d` and then lifting at `c`. -/
theorem substAt_liftAt_of_le {Atom : Type u} {c d : ℕ} (h : d ≤ c) (b A : SOProposition Atom) :
    (b.liftAt (c + 1)).substAt d (A.liftAt c) = (b.substAt d A).liftAt c := by
  induction b generalizing c d A with
  | tvar i =>
    have hl : ∀ (P : Prop) (inst : Decidable P) (x y : SOProposition Atom),
        (@ite _ P inst x y).liftAt c = @ite _ P inst (x.liftAt c) (y.liftAt c) := by
      intro P inst x y; cases inst <;> rfl
    simp only [substAt, liftAt, hl]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  | tvarDual i =>
    have hl : ∀ (P : Prop) (inst : Decidable P) (x y : SOProposition Atom),
        (@ite _ P inst x y).liftAt c = @ite _ P inst (x.liftAt c) (y.liftAt c) := by
      intro P inst x y; cases inst <;> rfl
    simp only [substAt, liftAt, hl, liftAt_dual]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  | ex b ih =>
    simp only [substAt, liftAt]
    rw [liftAt_liftAt_of_le (Nat.zero_le c) A,
      ih (c := c + 1) (d := d + 1) (A := A.liftAt 0) (Nat.add_le_add_right h 1)]
  | all b ih =>
    simp only [substAt, liftAt]
    rw [liftAt_liftAt_of_le (Nat.zero_le c) A,
      ih (c := c + 1) (d := d + 1) (A := A.liftAt 0) (Nat.add_le_add_right h 1)]
  | _ => simp_all [substAt, liftAt]

/-- For `d ≤ c`, substituting `a` at `d` and then `A` at `c` equals substituting
`A.liftAt d` at `c + 1` and then `a.substAt c A` at `d`. -/
theorem substAt_substAt_of_le {Atom : Type u} {c d : ℕ} (h : d ≤ c)
    (b a A : SOProposition Atom) :
    (b.substAt d a).substAt c A = (b.substAt (c + 1) (A.liftAt d)).substAt d (a.substAt c A) := by
  induction b generalizing c d a A with
  | tvar i =>
    have hs : ∀ (k : ℕ) (P : Prop) (inst : Decidable P) (x y X : SOProposition Atom),
        (@ite _ P inst x y).substAt k X = @ite _ P inst (x.substAt k X) (y.substAt k X) := by
      intro k P inst x y X; cases inst <;> rfl
    simp only [substAt, hs, substAt_liftAt]
    split_ifs <;> first | rfl | (exfalso; omega)
  | tvarDual i =>
    have hs : ∀ (k : ℕ) (P : Prop) (inst : Decidable P) (x y X : SOProposition Atom),
        (@ite _ P inst x y).substAt k X = @ite _ P inst (x.substAt k X) (y.substAt k X) := by
      intro k P inst x y X; cases inst <;> rfl
    simp only [substAt, hs, substAt_liftAt, ← substAt_dual]
    split_ifs <;> first | rfl | (exfalso; omega)
  | ex b ih =>
    simp only [substAt]
    rw [ih (c := c + 1) (d := d + 1) (a := a.liftAt 0) (A := A.liftAt 0)
        (Nat.add_le_add_right h 1),
      liftAt_liftAt_of_le (Nat.zero_le d) A, liftAt_substAt_of_le (Nat.zero_le c) a A]
  | all b ih =>
    simp only [substAt]
    rw [ih (c := c + 1) (d := d + 1) (a := a.liftAt 0) (A := A.liftAt 0)
        (Nat.add_le_add_right h 1),
      liftAt_liftAt_of_le (Nat.zero_le d) A, liftAt_substAt_of_le (Nat.zero_le c) a A]
  | _ => simp_all [substAt]

/-- A proposition is a lift at cutoff `c` exactly when the variable at depth `c` does not
occur in it. -/
theorem mem_range_liftAt_iff {Atom : Type u} {c : ℕ} {b : SOProposition Atom} :
    b ∈ Set.range (liftAt c) ↔ b.occursFree c = false := by
  have hlift : ∀ (b' : SOProposition Atom) (k : ℕ), (b'.liftAt k).occursFree k = false := by
    intro b'
    induction b' with
    | tvar i => intro k; by_cases h : i < k <;> simp [liftAt, occursFree, h] <;> omega
    | tvarDual i => intro k; by_cases h : i < k <;> simp [liftAt, occursFree, h] <;> omega
    | _ => intro k; simp_all [liftAt, occursFree]
  constructor
  · rintro ⟨b', rfl⟩
    exact hlift b' c
  · intro hb
    induction b generalizing c with
    | tvar i =>
      have hi : i ≠ c := by simpa [occursFree] using hb
      by_cases h : i < c
      · exact ⟨tvar i, by simp [liftAt, h]⟩
      · exact ⟨tvar (i - 1), by simp [liftAt, show ¬ i - 1 < c by omega]; omega⟩
    | tvarDual i =>
      have hi : i ≠ c := by simpa [occursFree] using hb
      by_cases h : i < c
      · exact ⟨tvarDual i, by simp [liftAt, h]⟩
      · exact ⟨tvarDual (i - 1), by simp [liftAt, show ¬ i - 1 < c by omega]; omega⟩
    | atom x => exact ⟨atom x, rfl⟩
    | atomDual x => exact ⟨atomDual x, rfl⟩
    | one => exact ⟨one, rfl⟩
    | zero => exact ⟨zero, rfl⟩
    | top => exact ⟨top, rfl⟩
    | bot => exact ⟨bot, rfl⟩
    | tensor a b iha ihb =>
      simp only [occursFree, Bool.or_eq_false_iff] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨tensor a' b', rfl⟩
    | parr a b iha ihb =>
      simp only [occursFree, Bool.or_eq_false_iff] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨parr a' b', rfl⟩
    | oplus a b iha ihb =>
      simp only [occursFree, Bool.or_eq_false_iff] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨oplus a' b', rfl⟩
    | «with» a b iha ihb =>
      simp only [occursFree, Bool.or_eq_false_iff] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨.with a' b', rfl⟩
    | bang a ih =>
      obtain ⟨a', rfl⟩ := ih (by simpa [occursFree] using hb)
      exact ⟨bang a', rfl⟩
    | quest a ih =>
      obtain ⟨a', rfl⟩ := ih (by simpa [occursFree] using hb)
      exact ⟨quest a', rfl⟩
    | ex b ih =>
      obtain ⟨b', rfl⟩ := ih (c := c + 1) (by simpa [occursFree] using hb)
      exact ⟨ex b', rfl⟩
    | all b ih =>
      obtain ⟨b', rfl⟩ := ih (c := c + 1) (by simpa [occursFree] using hb)
      exact ⟨all b', rfl⟩

/-- The embedding commutes with duality. -/
theorem ofCLL_dual {Atom : Type u} (a : Cslib.Logic.CLL.Proposition Atom) :
    ofCLL a.dual = (ofCLL a).dual := by
  induction a <;> simp_all [ofCLL, dual, Cslib.Logic.CLL.Proposition.dual]

/-- The embedding is injective. -/
theorem ofCLL_injective {Atom : Type u} : Function.Injective (ofCLL (Atom := Atom)) := by
  intro a b h
  induction a generalizing b with
  | atom x => cases b <;> simp_all [ofCLL]
  | atomDual x => cases b <;> simp_all [ofCLL]
  | one => cases b <;> simp_all [ofCLL]
  | zero => cases b <;> simp_all [ofCLL]
  | top => cases b <;> simp_all [ofCLL]
  | bot => cases b <;> simp_all [ofCLL]
  | tensor a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [ofCLL, reduceCtorEq, tensor.injEq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | parr a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [ofCLL, reduceCtorEq, parr.injEq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | oplus a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [ofCLL, reduceCtorEq, oplus.injEq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | «with» a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [ofCLL, reduceCtorEq, with.injEq] at h
    rw [ih₁ h.1, ih₂ h.2]
  | bang a₁ ih₁ =>
    cases b <;> simp only [ofCLL, reduceCtorEq, bang.injEq] at h
    rw [ih₁ h]
  | quest a₁ ih₁ =>
    cases b <;> simp only [ofCLL, reduceCtorEq, quest.injEq] at h
    rw [ih₁ h]

/-- The image of the embedding is exactly the propositions without variables or
quantifiers. -/
theorem isCLL_iff {Atom : Type u} {b : SOProposition Atom} : b.IsCLL ↔ ∃ a, ofCLL a = b := by
  constructor
  · intro hb
    induction b with
    | atom x => exact ⟨.atom x, rfl⟩
    | atomDual x => exact ⟨.atomDual x, rfl⟩
    | tvar i => simp [IsCLL] at hb
    | tvarDual i => simp [IsCLL] at hb
    | one => exact ⟨.one, rfl⟩
    | zero => exact ⟨.zero, rfl⟩
    | top => exact ⟨.top, rfl⟩
    | bot => exact ⟨.bot, rfl⟩
    | tensor a b iha ihb =>
      simp only [IsCLL] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨.tensor a' b', rfl⟩
    | parr a b iha ihb =>
      simp only [IsCLL] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨.parr a' b', rfl⟩
    | oplus a b iha ihb =>
      simp only [IsCLL] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨.oplus a' b', rfl⟩
    | «with» a b iha ihb =>
      simp only [IsCLL] at hb
      obtain ⟨a', rfl⟩ := iha hb.1
      obtain ⟨b', rfl⟩ := ihb hb.2
      exact ⟨.with a' b', rfl⟩
    | bang a ih =>
      simp only [IsCLL] at hb
      obtain ⟨a', rfl⟩ := ih hb
      exact ⟨.bang a', rfl⟩
    | quest a ih =>
      simp only [IsCLL] at hb
      obtain ⟨a', rfl⟩ := ih hb
      exact ⟨.quest a', rfl⟩
    | ex b _ => simp [IsCLL] at hb
    | all b _ => simp [IsCLL] at hb
  · rintro ⟨a, rfl⟩
    induction a <;> simp_all [ofCLL, IsCLL]

/-- Lifting fixes the image of the embedding. -/
@[simp]
theorem liftAt_ofCLL {Atom : Type u} (c : ℕ) (a : Cslib.Logic.CLL.Proposition Atom) :
    (ofCLL a).liftAt c = ofCLL a := by
  induction a generalizing c <;> simp_all [ofCLL, liftAt]

/-- Substitution fixes the image of the embedding. -/
@[simp]
theorem substAt_ofCLL {Atom : Type u} (c : ℕ) (a : Cslib.Logic.CLL.Proposition Atom)
    (A : SOProposition Atom) : (ofCLL a).substAt c A = ofCLL a := by
  induction a generalizing c A <;> simp_all [ofCLL, substAt]

/-- Lifting preserves and reflects "why not" propositions. -/
@[simp]
theorem isQuest_liftAt {Atom : Type u} (c : ℕ) (b : SOProposition Atom) :
    (b.liftAt c).isQuest = b.isQuest := by
  cases b <;> rfl

/-- Substitution preserves "why not" propositions. This theorem proves preservation only; the
converse fails, for example substituting a "why not" proposition at depth `c` into `tvar c`
gives a "why not" proposition, while `tvar c` is not one. -/
theorem isQuest_substAt {Atom : Type u} {b : SOProposition Atom} (h : b.isQuest = true) (c : ℕ)
    (A : SOProposition Atom) : (b.substAt c A).isQuest = true := by
  cases b <;> first | rfl | simp [isQuest] at h

end SOProposition

end Cslib.Logic.CLL.SecondOrder
