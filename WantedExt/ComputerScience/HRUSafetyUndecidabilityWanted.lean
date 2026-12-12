/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.AccessControl.HRU.Basic
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Decidability.Reductions
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Set.Card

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

-- `Fin.ofNat (n + 1) x`, the residue of `x` modulo `n + 1`, with its `NeZero` instance given
-- explicitly by the core instance `Nat.instNeZeroSucc`, so that no definition below abstracts
-- an auxiliary proof.
def ofNatSucc (n x : ℕ) : Fin (n + 1) :=
  @Fin.ofNat (n + 1) (@Nat.instNeZeroSucc n) x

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

/-- A protection system is mono-operational when every command body consists of exactly one
primitive operation. Source: Harrison, Ruzzo and Ullman (1976), Section 4. -/
def ProtectionSystem.IsMonoOperational {R : Type*} (ps : ProtectionSystem R) : Prop :=
  ∀ c ∈ ps.commands, c.body.length = 1

/-- **The corrected bound on mono-operational HRU runs.** For a finite alphabet of rights and an
infinite supply of names, a mono-operational system is unsafe for `r` from `Q₀` exactly when some
run of at most `|R| (|S₀| + 1) (|O₀| + 2) + 4 + |R| (2 |S₀| + |O₀| + 2)` commands
witnesses unsafety. `S₀` and `O₀` are the subjects and objects of `Q₀`. Following the source's
convention, the run ends at a configuration from which a command leaks `r`; that command is not
counted in the run's length. The right must be absent from the cell at the end of the run, not
necessarily in `Q₀`. This uses the full HRU model, including deletion and destruction.

Sources: M. A. Harrison, W. L. Ruzzo and J. D. Ullman, *Protection in operating systems*,
Communications of the ACM 19(8), 1976, Theorem 1, with the corrected bound from M. V. Tripunitara
and N. Li, *The foundational work of Harrison–Ruzzo–Ullman revisited*, CERIAS TR 2006-33,
Section 3, Theorem 1, case 5. -/
theorem_wanted ProtectionSystem.unsafe_iff_bounded_monoOperational_run
    {R N : Type*} [Finite R] [Infinite N]
    (ps : ProtectionSystem R) (hmono : ps.IsMonoOperational) (Q₀ : Configuration R N) (r : R) :
    ps.Unsafe r Q₀ ↔
      ∃ (run : List (Σ c : Command R, Fin c.arity → N)) (Q : Configuration R N),
        ps.lts.MTr Q₀ run Q ∧ ps.Leaks r Q ∧
          run.length ≤ Nat.card R * (Q₀.subjects.ncard + 1) * (Q₀.objects.ncard + 2) + 4 +
            Nat.card R * (2 * Q₀.subjects.ncard + Q₀.objects.ncard + 2)

open MetaMathlibExt in
local instance : BitstringEncoding (Fin 6) where
  encode tag := BitstringEncoding.bitEncode tag.val
  decode w := (BitstringEncoding.bitDecode (α := ℕ) w).bind fun n ↦
    if h : n < 6 then some ⟨n, h⟩ else none
  decode_encode tag := by
    rw [BitstringEncoding.bitDecode_bitEncode]
    change (if h : tag.val < 6 then some (⟨tag.val, h⟩ : Fin 6) else none) = some tag
    rw [dite_eq_left tag.isLt]

/-- For the size-sensitive statement, the arity minus one is the length of a bit list,
followed by the existing command's tests and body. This is an encoding convention. -/
private abbrev ExplicitArityCommand :=
  List Bool × List (ℕ × ℕ × ℕ) × List OperationDescription

/-- Finite HRU input syntax with one bit-list header for the number of generic rights minus
one and another for each command's arity minus one. Only the lengths of these headers matter;
the rest of the syntax is unchanged. This is an encoding convention. -/
private abbrev ExplicitSizeSafetyInput :=
  List Bool × List ExplicitArityCommand × ConfigurationDescription × ℕ

/-- Interpret the header lengths in the existing `SafetyInput` syntax; this changes only the
representation of the right-alphabet size and each command's arity. -/
private def ExplicitSizeSafetyInput.toSafetyInput (d : ExplicitSizeSafetyInput) : SafetyInput :=
  (d.1.length, d.2.1.map (fun c ↦ (c.1.length, c.2)), d.2.2)

/-- **Decidability and NP membership for mono-operational HRU safety.** Among finite `SafetyInput`s,
being both mono-operational and safe is decidable by a multi-stack Turing machine. The bitstring
language accepting exactly the mono-operational, unsafe inputs is in NP when the number of generic
rights and the arities are represented by lengths of lists (each length is one less than that
size). This makes these sizes explicit in the input rather than binary counts. The remaining
fields use standard product, list, and natural-number bitstring encodings, with the six operation
tags encoded as values in `0, …, 5`. An undecodable word or a non-mono-operational system is not in
the language. Both claims use the existing HRU semantics with all six operations and natural-number
names. The bitstring representation is a convention of this formalization.

Sources: M. A. Harrison, W. L. Ruzzo and J. D. Ullman, *Protection in operating systems*,
Communications of the ACM 19(8), 1976, Theorem 1, and M. V. Tripunitara and N. Li,
*The foundational work of Harrison–Ruzzo–Ullman revisited*, CERIAS TR 2006-33,
Section 3, Theorem 1 (NP membership of right-leak unsafety). -/
theorem_wanted monoOperational_safety_decidable_and_unsafety_inNP :
    Cslib.Decidability.TM2Decidable (fun d : SafetyInput ↦ d.system.IsMonoOperational ∧ d.Safe) ∧
      ∃ L : Cslib.Complexity.DecisionProblem, L ∈ Cslib.Complexity.NP ∧
        ∀ w, L w = true ↔
          ∃ d : ExplicitSizeSafetyInput, MetaMathlibExt.BitstringEncoding.bitDecode w = some d ∧
            d.toSafetyInput.system.IsMonoOperational ∧ ¬ d.toSafetyInput.Safe

end Cslib.Security.AccessControl.HRU
