/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.WithOne.Defs

/-!
# Resource algebras

Composition is a total commutative semigroup operation, even on invalid resources.
The algebra uses semigroup divisibility for extension and `WithOne` for the
partial core and optional frames. A partial commutative monoid gives a resource
algebra by adjoining an absorbing invalid element to totalize its composition.

## References

* Ralf Jung, Robbert Krebbers, Jacques-Henri Jourdan, Aleš Bizjak, Lars Birkedal, and Derek Dreyer,
  *Iris from the ground up: a modular foundation for higher-order concurrent separation logic*,
  Journal of Functional Programming **28**, e20 (2018), §2.1 and Figure 3.
  <https://doi.org/10.1017/S0956796818000151>
-/

public section

namespace Cslib

/-- **Resource algebra.** On a carrier `M`, composition `*` is total, associative and
commutative. `Valid` is a predicate on `M`, and validity of `a * b` implies validity of `a`.
If `pcore a = ↑c` for `c : M`, then `c * a = a` and `pcore c = ↑c`. If moreover `a ∣ b`,
then `pcore b = ↑d` for some `d : M` with `c ∣ d`. Here extension `a ∣ b` means
`b = a * x` for some `x : M`; the witness cannot be the adjoined element of `WithOne M`.

In `WithOne M`, the adjoined `1` represents an absent core or absent frame. The lifted
composition multiplies two embedded resources as in `M` and treats the adjoined `1` as an
identity, even when the carrier itself has a unit. An algebra is unital when it has a valid
left identity `e : M` satisfying `pcore e = ↑e`; none of these data are required by the class.

Source: Jung, Krebbers, Jourdan, Bizjak, Birkedal, and Dreyer (2018), §2.1 and Figure 3. -/
class ResourceAlgebra (M : Type*) extends CommSemigroup M where
  /-- Whether a resource is valid. -/
  Valid : M → Prop
  /-- The partial core, with the adjoined `1` of `WithOne M` standing for no core. -/
  pcore : M → WithOne M
  /-- A defined core leaves its resource unchanged when composed on the left. -/
  pcore_mul {a c : M} : pcore a = ↑c → c * a = a
  /-- The core of a defined core is that same core. -/
  pcore_idem {a c : M} : pcore a = ↑c → pcore c = ↑c
  /-- Every extension of a resource with a defined core has a core extending that core. -/
  pcore_mono {a b c : M} : pcore a = ↑c → a ∣ b → ∃ d : M, pcore b = ↑d ∧ c ∣ d
  /-- Validity of a composition implies validity of its left factor. -/
  valid_mul_left {a b : M} : Valid (a * b) → Valid a

namespace ResourceAlgebra

variable {M : Type*}

/-- **Validity descends along extension.** In a resource algebra, if `a ∣ b` and `b` is valid,
then `a` is valid. -/
theorem valid_of_dvd [ResourceAlgebra M] {a b : M} (h : a ∣ b) (hb : Valid b) : Valid a := by
  obtain ⟨c, rfl⟩ := exists_eq_mul_right_of_dvd h
  exact valid_mul_left (b := c) hb

/-- **Total core in the presence of a core-fixed identity.** In a resource algebra with a left
identity `e` and `pcore e = ↑e`, each `a` has a core in the carrier that extends `e`. The identity
need not be valid for this conclusion. -/
theorem exists_pcore_of_unit [ResourceAlgebra M] {e : M} (he : ∀ a : M, e * a = a)
    (hc : pcore e = ↑e) (a : M) : ∃ c : M, pcore a = ↑c ∧ e ∣ c :=
  pcore_mono hc (Dvd.intro a (he a))

/-- **Totalization of a partial commutative monoid.** Suppose `op` is a commutative
`Option`-valued operation on `M`, has a left unit `e`, and is associative with undefined
intermediate products propagated by `Option.bind`. There is a resource algebra on `Option M`
whose product on `some a` and `some b` is `op a b`, whose new element `none` is absorbing and
is the only invalid element, and whose unit and constant core are both `some e` (the latter
embedded into `WithOne (Option M)`). -/
theorem exists_of_partialCommMonoid (op : M → M → Option M) (e : M)
    (unit : ∀ a, op e a = some a)
    (comm : ∀ a b, op a b = op b a)
    (assoc : ∀ a b c, (op a b).bind (fun ab => op ab c) = (op b c).bind (op a)) :
    ∃ R : ResourceAlgebra (Option M),
      (∀ a b, R.mul (some a) (some b) = op a b) ∧
      (∀ a, R.mul none a = none) ∧
      (∀ a, R.Valid a ↔ a.isSome) ∧
      (∀ a, R.mul (some e) a = a) ∧
      (∀ a, R.pcore a = ↑(some e)) := by
  let mul (a b : Option M) := a.bind fun a => b.bind (op a)
  have hunit (a) : mul (some e) a = a := by
    cases a with
    | none => rfl
    | some a => exact unit a
  let R : ResourceAlgebra (Option M) :=
    { mul := mul
      mul_assoc := by
        intro a b c
        cases a <;> cases b <;> cases c <;>
          first | rfl | apply Option.bind_fun_none | apply assoc
      mul_comm := by
        intro a b
        cases a <;> cases b <;> first | rfl | apply comm
      Valid := fun a => a.isSome
      pcore := fun _ => ↑(some e)
      pcore_mul := by
        intro a c hc
        obtain rfl := WithOne.coe_injective hc.symm
        exact hunit a
      pcore_idem := fun {_ _} hc => hc
      pcore_mono := by
        intro a b c hc _
        obtain rfl := WithOne.coe_injective hc.symm
        exact ⟨some e, rfl, some e, (hunit (some e)).symm⟩
      valid_mul_left := fun h => Option.isSome_of_isSome_bind h }
  exact ⟨R, fun _ _ => rfl, fun _ => rfl, fun _ => Iff.rfl, hunit, fun _ => rfl⟩

end ResourceAlgebra

end Cslib
