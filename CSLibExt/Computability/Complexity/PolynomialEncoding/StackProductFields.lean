/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
import CSLibExt.Computability.CookLevin

/-!
# Split a fixed sequence of fields of a nested product

A program is built by composing one delimiter split for each destination in
a fixed finite list. It accepts raw payloads exactly as the nested pair codec
does, leaving the final unframed field on the original stack. This does not
assume that natural payloads are canonical or silently validate the field types.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial MetaMathlibExt.BitstringEncoding

variable {K : Type} [DecidableEq K]

/-- **Split the leading framed fields to fixed destination stacks.** The rest is unframed.

Source: derived here. -/
noncomputable def splitFields (src tmp : K) : List K → Program K Unit
  | [] => pure ()
  | dest :: tail => bind (splitFrame src dest tmp) fun _ => splitFields src tmp tail

/-- **Store transformation specified by sequential field extraction.** Each extracted word is
prepended to its destination. A missing or malformed frame gives failure.

Source: derived here. -/
def splitFieldsSpec (src : K) : List K → Store K → Option (Store K)
  | [], S => some S
  | dest :: tail, S => (undelimit (S src)).bind fun (p, r) =>
      splitFieldsSpec src tail (setTwo S src dest r (p ++ S dest))

private theorem suffix_shorter {raw p r : List Bool}
    (h : undelimit raw = some (p, r)) : r.length ≤ raw.length := by
  have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp h
  rw [he, List.length_append]
  exact Nat.le_add_left _ _

/-- **Actual run and bound for the fixed field parser.** The linear factor in source length is
proved using the fact that each successful split consumes bits. No type's decoder is applied to
its payload by this parser.

Source: derived here. -/
theorem splitFields_run (src tmp : K) (hd : src ≠ tmp) (fields : List K) (S : Store K)
    (hs : src ∉ fields) (ht : tmp ∉ fields) (hTmp : S tmp = []) :
    Works (splitFields src tmp fields) ((fields.length + 1) * ((S src).length + 2)) S
      ((splitFieldsSpec src fields S).map fun T => ((), T)) := by
  induction fields generalizing S with
  | nil =>
    have h := pure_run () S
    exact h.mono (by simp)
  | cons dest fields ih =>
    have hsrc : src ≠ dest := fun he => hs (List.mem_cons.mpr (Or.inl he))
    have hdst : dest ≠ tmp := fun he => ht (List.mem_cons.mpr (Or.inl he.symm))
    have hs' : src ∉ fields := fun h => hs (List.mem_cons.mpr (Or.inr h))
    have ht' : tmp ∉ fields := fun h => ht (List.mem_cons.mpr (Or.inr h))
    have h₀ := splitFrame_run src dest tmp hsrc hd hdst S hTmp
    let C := (S src).length + 2
    have hC : C ≤ ((dest :: fields).length + 1) * C := calc
      C = 1 * C := (Nat.one_mul C).symm
      _ ≤ ((dest :: fields).length + 1) * C := Nat.mul_le_mul_right C (by omega)
    cases h : undelimit (S src) with
    | none =>
      have h₁ : Works (splitFrame src dest tmp) C S none := by
        simpa only [h, Option.map_none] using h₀
      have hh := bind_none (q := fun _ : Unit => splitFields src tmp fields) h₁
      simpa only [splitFields, splitFieldsSpec, h, Option.bind, Option.map_none] using
        hh.mono hC
    | some pr =>
      obtain ⟨p, r⟩ := pr
      let U := setTwo S src dest r (p ++ S dest)
      have h₁ : Works (splitFrame src dest tmp) C S (some ((), U)) := by
        simpa only [h, Option.map_some] using h₀
      have hu : U tmp = [] := by simp only [U, setTwo, update_of_ne hdst.symm,
        update_of_ne hd.symm, hTmp]
      have hu' : U src = r := by simp only [U, setTwo, update_of_ne hsrc, update_self]
      have h₂ := ih U hs' ht' hu
      have hr : (U src).length + 2 ≤ C := by
        rw [hu']
        exact Nat.add_le_add_right (suffix_shorter h) 2
      have hbound : C + (fields.length + 1) * ((U src).length + 2) ≤
          ((dest :: fields).length + 1) * C := calc
        _ ≤ C + (fields.length + 1) * C :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) C
        _ = ((dest :: fields).length + 1) * C := by
          have hlen : (dest :: fields).length + 1 = 1 + (fields.length + 1) := by
            simp only [List.length_cons]
            omega
          rw [hlen]
          simpa only [Nat.one_mul] using (Nat.add_mul 1 (fields.length + 1) C).symm
      have hh := bind_some (q := fun _ : Unit => splitFields src tmp fields) h₁ h₂
      simpa only [splitFields, splitFieldsSpec, h, Option.bind] using hh.mono hbound

end Cslib.Complexity.PolynomialEncoding.StackWords
