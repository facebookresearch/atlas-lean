/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic

public section

set_option autoImplicit false

namespace Cslib.Hoare

/-- A bounded partial disk; each allocated block has a latest value and a finite history. -/
abbrev AsynchronousDisk (size : ℕ) (Value : Type*) :=
  Fin size → Option (Value × Finset Value)

/-- Operations and their exact laws for the asynchronous disk model. -/
structure AsynchronousDiskModel (size : ℕ) (Value : Type*) where
  read : AsynchronousDisk size Value → ℕ → Option Value
  write : AsynchronousDisk size Value → ℕ → Value → Option (AsynchronousDisk size Value)
  sync : AsynchronousDisk size Value → AsynchronousDisk size Value
  crash : AsynchronousDisk size Value → AsynchronousDisk size Value → Prop
  crashThenRecover :
    (AsynchronousDisk size Value → AsynchronousDisk size Value → Prop) →
      AsynchronousDisk size Value → AsynchronousDisk size Value → Prop
  read_spec : ∀ (disk : AsynchronousDisk size Value) (address : ℕ),
    read disk address =
      if h : address < size then (disk ⟨address, h⟩).map Prod.fst else none
  write_spec : ∀ (disk : AsynchronousDisk size Value) (address : ℕ) (value : Value),
    letI : DecidableEq Value := Classical.decEq Value
    write disk address value =
      if h : address < size then
        match disk ⟨address, h⟩ with
        | none => none
        | some (latest, previous) =>
            some (Function.update disk ⟨address, h⟩ (some (value, insert latest previous)))
      else none
  sync_spec : ∀ (disk : AsynchronousDisk size Value) (i : Fin size),
    sync disk i = (disk i).map fun block => (block.1, ∅)
  crash_spec : ∀ (before after : AsynchronousDisk size Value),
    crash before after ↔
      ∀ i : Fin size,
        match before i with
        | none => after i = none
        | some (latest, previous) =>
            ∃ value : Value, (value = latest ∨ value ∈ previous) ∧ after i = some (value, ∅)
  crashThenRecover_spec :
    ∀ (recovery : AsynchronousDisk size Value → AsynchronousDisk size Value → Prop)
      (before after : AsynchronousDisk size Value),
      crashThenRecover recovery before after ↔
        ∃ crashed : AsynchronousDisk size Value, crash before crashed ∧ recovery crashed after

/-- The asynchronous disk model of Crash Hoare logic: a bounded partial disk of latest values
and finite histories, latest-value reads, whole-block writes retaining the old latest value,
and completed global synchronization clearing histories. Missing or out-of-range accesses fail.
Crashes permit every combination of whole latest-or-previous values at allocated blocks and
clear their histories; recovery then runs on the selected disk. Independence is nondeterministic,
with no probability distribution imposed. Synchronization describes its completed effect, and
recovery is supplied as an arbitrary relation following one crash.

Source: H. Chen, D. Ziegler, T. Chajed, A. Chlipala, M. F. Kaashoek, and N. Zeldovich,
*Using Crash Hoare logic for certifying the FSCQ file system*, SOSP 2015, Section 3 and Figure 3.
-/
def_wanted asynchronousDiskModel (size : ℕ) (Value : Type*) :
  AsynchronousDiskModel size Value

end Cslib.Hoare
