/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPrepend

/-!
# Produce and prepend a framed payload only on a selected row

A Boolean query guards the payload computation. The payload stack is private
and starts empty, so the selected row restores it when framing the result.
Nonselected rows preserve the store and emit nothing.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt BitstringEncoding StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **When selected, compute one payload and prepend its framed word.**

Source: derived here. -/
noncomputable def stackGuardedFrame (test : Program K Bool) (make : Program K Unit)
    (src out tmp : K) : Program K Unit :=
  bind test fun yes => if yes then bind make (fun _ => prependFrame src out tmp) else pure ()

/-- **Actual bounded framed emission with an exact optional chunk.** When the query succeeds
only the destination changes, and the payload's scratch stack returns empty.

Source: derived here. -/
theorem stackGuardedFrame_run (test : Program K Bool) (make : Program K Unit)
    (src out tmp : K) (hso : src ≠ out) (hst : src ≠ tmp) (hot : out ≠ tmp)
    (S : Store K) (yes : Bool) (word : List Bool) (A B L : ℕ)
    (hs : S src = []) (ht : S tmp = []) (hLen : word.length ≤ L)
    (hTest : Works test A S (some (yes, S)))
    (hMake : yes = true → Works make B S (some ((), update S src word))) :
    Works (stackGuardedFrame test make src out tmp) (A + (B + (3 * L + 3))) S
      (some ((), update S out ((if yes then delimit word else []) ++ S out))) := by
  let R := prependFrame src out tmp
  let tail (yes : Bool) := if yes then bind make (fun _ => R) else pure ()
  change Works (bind test tail) _ S _
  cases yes with
  | false =>
    have H := bind_some (q := tail) hTest (pure_run () S)
    have hTime : A + 1 ≤ A + (B + (3 * L + 3)) := by omega
    simpa only [Bool.false_eq_true, ite_false, List.nil_append, update_eq_self] using H.mono hTime
  | true =>
    let T := update S src word
    have hT : T tmp = [] := (update_of_ne hst.symm _ _).trans ht
    have hFr := prependFrame_run src out tmp hso hst hot T hT
    have hSrc : T src = word := update_self _ _ _
    have hOut : T out = S out := update_of_ne hso.symm _ _
    have hPost : setTwo T src out [] (delimit word ++ S out) =
        update S out (delimit word ++ S out) := by
      unfold setTwo T
      rw [update_idem, ← hs, update_eq_self]
    rw [hSrc, hOut, hPost] at hFr
    have hR : Works R (3 * L + 3) T (some ((), update S out (delimit word ++ S out))) :=
      hFr.mono (by omega)
    exact bind_some (q := tail) hTest (bind_some (q := fun _ : Unit => R) (hMake rfl) hR)

end Cslib.Complexity.PolynomialEncoding.StackWords
