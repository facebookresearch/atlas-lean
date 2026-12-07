/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.TimedIMP.Syntax
public import Mathlib.Logic.Function.Basic

/-!
# Timed big-step semantics of IMP with integer states

The inductive judgment records a terminating run from a string-to-integer state,
counting one unit for each skip, assignment, and guard evaluation. In particular,
a loop pays for the final false test even if its body never ran.

## References

* Maximilian P. L. Haslbeck and Tobias Nipkow,
  *Hoare Logics for Time Bounds: A Study in Meta Theory*,
  TACAS 2018, LNCS 10805, Springer (2018), pp. 155–171, §2, p. 156.
  <https://doi.org/10.1007/978-3-319-89960-2_9>
* Maximilian P. L. Haslbeck and Tobias Nipkow, *Hoare Logics for Time Bounds*,
  Archive of Formal Proofs (2018), release of 6 February 2026, §3.1 (`big_step_t`).
  <https://www.isa-afp.org/entries/Hoare_Time.html>
-/

public section

namespace Cslib.TimedIMP

/-- **Timed big-step semantics of IMP with integer states.** `BigStep c s p t` means that command
`c` terminates from `s : String → Int` in `t : String → Int` after exactly `p : Nat` time units.
It is the least relation closed under these rules:

* Skip returns `s` in one unit. Assignment `x := a` takes one unit and changes only `x`, to the
  value of `a` evaluated in `s` (with floor division, zero at divisor zero).
* A sequence adds the first command's time from `s` to the intermediate state and the second
  command's time from that state to `t`.
* A conditional tests the guard in `s` and runs only the selected branch, from `s` to `t`. If the
  branch takes `p` units, the conditional takes `p + 1`.
* A loop with a false guard in `s` returns `s` in one unit. With a true guard in `s`, the body
  runs from `s` to an intermediate state in `pBody` units, and the loop runs again from there to
  `t` in `pRest` units. The time is `1 + pBody + pRest`.

Source: Haslbeck and Nipkow, TACAS 2018, §2, p. 156; AFP *Hoare Logics for Time Bounds*,
release of 6 February 2026, §3.1 (`big_step_t`). -/
inductive BigStep : Cmd → (String → Int) → Nat → (String → Int) → Prop where
  | skip (s : String → Int) : BigStep .skip s 1 s
  | assign (s : String → Int) (x : String) (a : AExp) :
      BigStep (.assign x a) s 1 (Function.update s x (a.eval s))
  | seq {c₁ c₂ : Cmd} {s u t : String → Int} {p₁ p₂ : Nat}
      (first : BigStep c₁ s p₁ u) (second : BigStep c₂ u p₂ t) :
      BigStep (.seq c₁ c₂) s (p₁ + p₂) t
  | iteTrue {b : BExp} {c₁ c₂ : Cmd} {s t : String → Int} {p : Nat}
      (guard : b.eval s = true) (branch : BigStep c₁ s p t) :
      BigStep (.ite b c₁ c₂) s (p + 1) t
  | iteFalse {b : BExp} {c₁ c₂ : Cmd} {s t : String → Int} {p : Nat}
      (guard : b.eval s = false) (branch : BigStep c₂ s p t) :
      BigStep (.ite b c₁ c₂) s (p + 1) t
  | whileFalse {b : BExp} {c : Cmd} {s : String → Int}
      (guard : b.eval s = false) : BigStep (.while b c) s 1 s
  | whileTrue {b : BExp} {c : Cmd} {s u t : String → Int} {pBody pRest : Nat}
      (guard : b.eval s = true) (body : BigStep c s pBody u)
      (rest : BigStep (.while b c) u pRest t) :
      BigStep (.while b c) s (1 + pBody + pRest) t

end Cslib.TimedIMP
