/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProductFields
import CSLibExt.Computability.CookLevin

/-!
# A composable schedule for unpacking fixed nested products

Each action opens a fixed number of leading fields on one stack. The scratch
stack is preserved, and the length invariant depends only on the raw bit
lengths, not on the values of the payloads. Schedules are compiled at the time
that the finite machine is constructed.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial MetaMathlibExt.BitstringEncoding

variable {K : Type} [DecidableEq K]

/-- **The operations in a fixed unpacking schedule.** Each source retains its unframed tail.

Source: derived here. -/
abbrev FieldJobs (K : Type) := List (K × List K)

/-- **Compile the field schedule into the finite stack program.**

Source: derived here. -/
noncomputable def unpackFields (tmp : K) : FieldJobs K → Program K Unit
  | [] => pure ()
  | (src, dests) :: rest => bind (splitFields src tmp dests) fun _ => unpackFields tmp rest

/-- **The precise final store of the field schedule, when every split succeeds.**

Source: derived here. -/
def unpackFieldsSpec : FieldJobs K → Store K → Option (Store K)
  | [], S => some S
  | (src, dests) :: rest, S => (splitFieldsSpec src dests S).bind (unpackFieldsSpec rest)

/-- **The schedule uses a separate scratch stack.**

Source: derived here. -/
def FieldJobs.Valid (tmp : K) (jobs : FieldJobs K) : Prop :=
  ∀ job ∈ jobs, job.1 ≠ tmp ∧ job.1 ∉ job.2 ∧ tmp ∉ job.2

/-- **A bound on the length of each stack after a fixed field sequence.** It allows the
same destination to be appended to more than once; the sequence length is fixed statically.

Source: derived here. -/
theorem splitFieldsSpec_frame (src tmp : K) (dests : List K) (S T : Store K) (L : ℕ)
    (hst : src ≠ tmp) (ht : tmp ∉ dests) (he : splitFieldsSpec src dests S = some T)
    (hL : ∀ k, (S k).length ≤ L) : T tmp = S tmp ∧ ∀ k, (T k).length ≤ 2 ^ dests.length * L := by
  induction dests generalizing S L with
  | nil =>
    have hST : S = T := Option.some.inj he
    subst T
    exact ⟨rfl, by simpa only [List.length_nil, pow_zero, Nat.one_mul] using hL⟩
  | cons dest rest ih =>
    have hd : dest ≠ tmp := fun h => ht (List.mem_cons.mpr (Or.inl h.symm))
    have ht' : tmp ∉ rest := fun h => ht (List.mem_cons.mpr (Or.inr h))
    cases hu : undelimit (S src) with
    | none => simp only [splitFieldsSpec, hu, Option.bind, reduceCtorEq] at he
    | some out =>
      obtain ⟨p, r⟩ := out
      let U := setTwo S src dest r (p ++ S dest)
      have hf : splitFieldsSpec src rest U = some T := by
        simpa only [splitFieldsSpec, hu, Option.bind] using he
      have hp : p.length ≤ L ∧ r.length ≤ L := by
        have hl := hL src
        rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, List.length_append,
          length_delimit] at hl
        omega
      have hfL (k : K) : (U k).length ≤ 2 * L := by
        by_cases hk : k = dest
        · subst k
          have hz := hL dest
          simp only [U, setTwo, update_self, List.length_append]
          omega
        by_cases hk' : k = src
        · subst k
          simp only [U, setTwo, update_of_ne hk, update_self]
          omega
        have hz := hL k
        simp only [U, setTwo, update_of_ne hk, update_of_ne hk']
        omega
      obtain ⟨hfTmp, hT⟩ := ih U (2 * L) ht' hf hfL
      refine ⟨hfTmp.trans ?_, fun k => ?_⟩
      · simp only [U, setTwo, update_of_ne hst.symm, update_of_ne hd.symm]
      · have hmul : 2 ^ rest.length * (2 * L) = 2 ^ (dest :: rest).length * L := by
          rw [List.length_cons, pow_succ, Nat.mul_assoc]
        exact (hT k).trans_eq hmul

/-- **Time for a fixed unpacking schedule.** Multipliers depend only on the finite schedule.

Source: derived here. -/
def FieldJobs.time : FieldJobs K → ℕ → ℕ
  | [], _ => 1
  | (_, ds) :: rest, L => (ds.length + 1) * (L + 2) + FieldJobs.time rest (2 ^ ds.length * L)

/-- **Actual bounded unpacking run.** The bound composes the concrete delimiter machines.

Source: derived here. -/
theorem unpackFields_run (jobs : FieldJobs K) (tmp : K) (hv : jobs.Valid tmp)
    (S : Store K) (L : ℕ) (hTmp : S tmp = []) (hL : ∀ k, (S k).length ≤ L) :
    Works (unpackFields tmp jobs) (jobs.time L) S
      ((unpackFieldsSpec jobs S).map fun T => ((), T)) := by
  induction jobs generalizing S L with
  | nil => exact pure_run () S
  | cons job rest ih =>
    obtain ⟨src, ds⟩ := job
    obtain ⟨hd, hs, ht⟩ := hv (src, ds) List.mem_cons_self
    have hv' : FieldJobs.Valid tmp rest := fun j hj => hv j (List.mem_cons_of_mem _ hj)
    have ha := (splitFields_run src tmp hd ds S hs ht hTmp).mono
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hL src) 2))
    cases he : splitFieldsSpec src ds S with
    | none =>
      have ha' : Works (splitFields src tmp ds) ((ds.length + 1) * (L + 2)) S none :=
        by simpa only [he, Option.map_none] using ha
      have hh := bind_none (q := fun _ : Unit => unpackFields tmp rest) ha'
      have hb : (ds.length + 1) * (L + 2) ≤ FieldJobs.time ((src, ds) :: rest) L := by
        rw [FieldJobs.time]
        exact Nat.le_add_right _ _
      simpa only [unpackFields, unpackFieldsSpec, he, Option.bind, Option.map_none] using hh.mono hb
    | some U =>
      have ha' : Works (splitFields src tmp ds) ((ds.length + 1) * (L + 2)) S
          (some ((), U)) := by simpa only [he, Option.map_some] using ha
      obtain ⟨hU, hB⟩ := splitFieldsSpec_frame src tmp ds S U L hd ht he hL
      have hh := bind_some (q := fun _ : Unit => unpackFields tmp rest) ha'
        (ih hv' U _ (hU.trans hTmp) hB)
      simpa only [unpackFields, FieldJobs.time, unpackFieldsSpec, he, Option.bind] using hh

end Cslib.Complexity.PolynomialEncoding.StackWords
