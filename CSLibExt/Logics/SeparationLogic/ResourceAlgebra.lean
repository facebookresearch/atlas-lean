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
partial core and optional frames.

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

/-- **Composition of a constructed resource algebra.** For a commutative semigroup and
validity and core data satisfying the resource-algebra laws, `ResourceAlgebra.mk` uses the
supplied semigroup's multiplication as its composition. -/
theorem mul_mk [CommSemigroup M] {valid : M → Prop} {core : M → WithOne M}
    {hcore_mul hcore_idem hcore_mono hvalid_mul_left} (a b : M) :
    (ResourceAlgebra.mk valid core hcore_mul hcore_idem hcore_mono hvalid_mul_left).mul a b =
      a * b := rfl

/-- **Validity descends along extension.** In a resource algebra, if `a ∣ b` and `b` is valid,
then `a` is valid. -/
theorem valid_of_dvd [ResourceAlgebra M] {a b : M} (h : a ∣ b) (hb : Valid b) : Valid a := by
  obtain ⟨c, rfl⟩ := exists_eq_mul_right_of_dvd h
  exact valid_mul_left (b := c) hb

end ResourceAlgebra

end Cslib
