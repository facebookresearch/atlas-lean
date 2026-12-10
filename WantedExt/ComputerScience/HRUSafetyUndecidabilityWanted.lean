/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.AccessControl.HRU.Basic
public import CSLibExt.Computability.Decidability.Reductions
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Dedup

public section

set_option autoImplicit false

namespace Cslib.Security.AccessControl.HRU

/-- Finite operation syntax: a tag, a right index, and two parameter indices. Tags
`0, 1, 2, 3, 4, 5` mean enter, delete, create subject, destroy subject, create object,
and destroy object, respectively. Unary operations use the first parameter index. -/
abbrev OperationDescription := Fin 6 × ℕ × ℕ × ℕ

/-- A command description consists of its arity minus one, its positive membership tests
`(right, subject parameter, object parameter)`, and its ordered operation body. -/
abbrev CommandDescription := ℕ × List (ℕ × ℕ × ℕ) × List OperationDescription

/-- Finite initial data: subject names, object names, and occupied matrix entries
`(subject, object, right)`. Subjects outside the object list and entries outside the
subject/object domain are discarded. -/
abbrev ConfigurationDescription := List ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- A safety input gives the number of generic rights minus one, a finite command list,
a finite initial configuration, and the designated right index. All right indices are
read modulo the alphabet size, and parameter indices modulo the command arity. -/
abbrev SafetyInput := ℕ × List CommandDescription × ConfigurationDescription × ℕ

theorem neZero_succ (n : ℕ) : NeZero (n + 1) :=
  ⟨Nat.succ_ne_zero n⟩

-- `Fin.ofNat (n + 1) x`, the residue of `x` modulo `n + 1`, with its `NeZero` instance given
-- by the named lemma `neZero_succ`, so that no definition below abstracts an auxiliary proof.
def ofNatSucc (n x : ℕ) : Fin (n + 1) :=
  @Fin.ofNat (n + 1) (neZero_succ n) x

theorem ConfigurationDescription.objects_finite (d : ConfigurationDescription) :
    {o | o ∈ d.2.1}.Finite :=
  d.2.1.finite_toSet

theorem ConfigurationDescription.subjects_subset_objects (d : ConfigurationDescription) :
    ∀ x ∈ {s | s ∈ d.1 ∧ s ∈ d.2.1}, x ∈ d.2.1 :=
  fun _ h ↦ h.2

theorem ConfigurationDescription.mem_of_mem_matrix (k : ℕ) (d : ConfigurationDescription)
    {s o : ℕ} {r : Fin (k + 1)}
    (h : r ∈ {r | (s ∈ d.1 ∧ s ∈ d.2.1) ∧ o ∈ d.2.1 ∧
      ∃ t ∈ d.2.2, t.1 = s ∧ t.2.1 = o ∧ ofNatSucc k t.2.2 = r}) :
    s ∈ {s | s ∈ d.1 ∧ s ∈ d.2.1} ∧ o ∈ {o | o ∈ d.2.1} :=
  ⟨h.1, h.2.1⟩

def OperationDescription.decode (k a : ℕ) (d : OperationDescription) :
    PrimOp (Fin (k + 1)) (Fin (a + 1)) :=
  let r := ofNatSucc k d.2.1
  let s := ofNatSucc a d.2.2.1
  let o := ofNatSucc a d.2.2.2
  if d.1.val = 0 then .enter r s o
  else if d.1.val = 1 then .delete r s o
  else if d.1.val = 2 then .createSubject s
  else if d.1.val = 3 then .destroySubject s
  else if d.1.val = 4 then .createObject s
  else .destroyObject s

def CommandDescription.decode (k : ℕ) (d : CommandDescription) : Command (Fin (k + 1)) where
  arity := d.1 + 1
  condition := d.2.1.map fun t ↦
    (ofNatSucc k t.1, ofNatSucc d.1 t.2.1, ofNatSucc d.1 t.2.2)
  body := d.2.2.map (OperationDescription.decode k d.1)

def ConfigurationDescription.decode (k : ℕ) (d : ConfigurationDescription) :
    Configuration (Fin (k + 1)) ℕ where
  subjects := {s | s ∈ d.1 ∧ s ∈ d.2.1}
  objects := {o | o ∈ d.2.1}
  objects_finite := ConfigurationDescription.objects_finite d
  subjects_subset_objects := ConfigurationDescription.subjects_subset_objects d
  matrix := fun s o ↦ {r | (s ∈ d.1 ∧ s ∈ d.2.1) ∧ o ∈ d.2.1 ∧
    ∃ t ∈ d.2.2, t.1 = s ∧ t.2.1 = o ∧ ofNatSucc k t.2.2 = r}
  mem_of_mem_matrix := ConfigurationDescription.mem_of_mem_matrix k d

def SafetyInput.system (d : SafetyInput) : ProtectionSystem (Fin (d.1 + 1)) where
  commands := (d.2.1.map (CommandDescription.decode d.1)).toFinset

def SafetyInput.Safe (d : SafetyInput) : Prop :=
  ¬d.system.Unsafe (ofNatSucc d.1 d.2.2.2)
    (ConfigurationDescription.decode d.1 d.2.2.1)

/-- **Safety is undecidable for protection systems.** No multi-stack Turing machine decides
whether the given finite initial configuration of the given protection system is safe for
the designated generic right. Safety is exactly the negation of `ProtectionSystem.Unsafe`,
including leaks within executable command prefixes and absence of the right immediately
before its entry.

The input uses the standard primitive-recursive encodings of finite products, lists,
natural numbers, and `Fin 6`; its interpretation is the explicit finite syntax above.
Each input has a finite nonempty right alphabet `Fin (k + 1)`, and names are natural numbers,
so fresh subjects and objects are unbounded. Commands have positive arity; a zero-arity
command has no tests or operations and can be omitted without affecting safety.

Source: M. A. Harrison, W. L. Ruzzo and J. D. Ullman, "Protection in operating systems",
*Communications of the ACM* 19(8):461–471, 1976, Theorem 2. Its halting-problem reduction
uses the undecidability formalized by `Cslib.Decidability.not_tm2Decidable_halts`. -/
theorem_wanted not_tm2Decidable_safety : ¬Cslib.Decidability.TM2Decidable SafetyInput.Safe

end Cslib.Security.AccessControl.HRU
