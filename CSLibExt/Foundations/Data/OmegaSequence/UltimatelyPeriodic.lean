/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Data.OmegaSequence.Init
public import MathlibExt.Dynamics.EventuallyPeriodicSequence
import Mathlib.Data.Nat.Periodic

/-!
# Ultimately periodic infinite words

Prepending a finite word preserves and reflects ultimate periodicity. An ultimately periodic
stream can be written as a finite prefix followed by repetitions of a nonempty finite word.

## References

* Vesa Halava and Tero Harju, *Undecidability of infinite Post correspondence problem for
  instances of size 9*, RAIRO – Theoretical Informatics and Applications 40(4), 2006,
  pp. 551–557, §1, p. 552, for the form $u v^\omega$.
* `CSLibExt.Computability.Decidability.InfinitePCP` previously gave the Lean argument relating
  the repeating-block form to a positive period on a suffix.
-/

public section

namespace Cslib.ωSequence

variable {A : Type*}

/-- **Ultimate periodicity is unaffected by a finite prefix.** Prepending a finite list `u`
to a stream `ω` gives an ultimately periodic stream if and only if `ω` is ultimately periodic. -/
theorem isUltimatelyPeriodic_append_iff (u : List A) (ω : ωSequence A) :
    MetaMathlibExt.IsUltimatelyPeriodic ⇑(u ++ω ω) ↔ MetaMathlibExt.IsUltimatelyPeriodic ⇑ω := by
  constructor
  · intro h
    obtain ⟨p, m, hp, hperiod⟩ := MetaMathlibExt.IsEventuallyPeriodic.witness_spec h
    refine MetaMathlibExt.IsEventuallyPeriodic.of_witness (n₀ := m) hp fun n hn ↦ ?_
    simpa only [Nat.add_assoc, get_append_right] using
      hperiod (u.length + n) (by omega)
  · intro h
    obtain ⟨p, m, hp, hperiod⟩ := MetaMathlibExt.IsEventuallyPeriodic.witness_spec h
    refine MetaMathlibExt.IsEventuallyPeriodic.of_witness (n₀ := u.length + m) hp fun n hn ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show u.length ≤ n by omega)
    simpa only [Nat.add_assoc, get_append_right] using hperiod k (by omega)

/-- **Ultimately periodic streams are a finite prefix followed by a repeating block.**
A stream `ω` is ultimately periodic if and only if it equals a possibly empty finite prefix `u`
followed by infinitely many repetitions of a nonempty finite list `v`. -/
theorem isUltimatelyPeriodic_iff_exists_append (ω : ωSequence A) :
    MetaMathlibExt.IsUltimatelyPeriodic ⇑ω ↔ ∃ u v : List A, ∃ hv : 0 < v.length,
      u ++ω ⟨fun n ↦ v[n % v.length]'(Nat.mod_lt n hv)⟩ = ω := by
  constructor
  · intro h
    obtain ⟨p, m, hp, hperiod⟩ := MetaMathlibExt.IsEventuallyPeriodic.witness_spec h
    have htail : Function.Periodic (ω.drop m) p := fun n ↦ by
      simpa only [get_drop, Nat.add_assoc] using hperiod (m + n) (by omega)
    refine ⟨ω.take m, (ω.drop m).take p, by simpa only [length_take] using hp, ?_⟩
    trans ω.take m ++ω ω.drop m
    · congr 1
      apply ωSequence.ext
      intro n
      simpa only [get_fun, take_get, length_take] using htail.map_mod_nat n
    · exact append_take_drop m ω
  · rintro ⟨u, v, hv, rfl⟩
    apply (isUltimatelyPeriodic_append_iff _ _).2
    exact MetaMathlibExt.IsEventuallyPeriodic.of_periodic hv fun n ↦ by
      simp only [get_fun, Nat.add_mod_right]

end Cslib.ωSequence
