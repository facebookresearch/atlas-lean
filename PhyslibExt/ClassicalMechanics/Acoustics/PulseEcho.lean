/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reflector depth from pulse-echo time

The depth of a stationary reflector from the echo time of a pulse at a constant sound speed.

## i. Overview

A transducer sends a pulse into a homogeneous medium with constant sound speed `c > 0` and
receives the echo of a stationary reflector at the same place. The pulse follows a straight path of
length `d` to the reflector and returns along the same path at the same speed, so each leg takes
`d / c` and the echo time, after any instrument delay is removed, is `t = d / c + d / c`. The depth
is then `d = c t / 2`, half the distance the pulse travels in the time `t`.

**Implementation notes.** `pulse_echo_depth` takes any reals `t` and `d`, without the page's
`t ≥ 0` and `d ≥ 0`, which the equivalence does not need; its proof uses `0 < c` only through
`c ≠ 0`. Neither source writes the formula. Urone and Hinrichs write that "the time for echoes to
return is directly proportional to the distance of the reflector" (Section 17.7, Figure 17.42),
and give about 1540 m/s as the speed of sound in tissue. Lacefield writes that the scanner "maps
the arrival time to the distance from the array, using an assumed speed of sound" (Section 13.1,
p. 311), assumes 1540 m/s, "the average sound speed of soft tissue" (Section 13.2.1, p. 313), and
counts "the round trip pulse travel time to and from the maximum depth" (Section 13.2.3, p. 317).
In Chapter 12 of the same handbook, which does not write the formula either, Lacefield writes
that "If the range gate is positioned at a depth z, the maximum PRF is c/(2z)" (Section 12.5.3,
p. 305), which uses the round-trip time `2 z / c`.

## ii. Key results

- `Acoustics.pulse_echo_depth`: for `c > 0`, `t = d / c + d / c` if and only if `d = c t / 2`.

## iii. Table of contents

- A. Depth from echo time

## iv. References

- P. P. Urone, R. Hinrichs, *College Physics 2e*, OpenStax (2022),
  <https://openstax.org/books/college-physics-2e/pages/17-7-ultrasound>: Section 17.7,
  "Ultrasound", "Ultrasound in Medical Diagnostics", Figure 17.42.
- J. C. Lacefield, "Ultrasound imaging", Chapter 13 of D. R. Dance, S. Christofides,
  A. D. A. Maidment, I. D. McLean and K. H. Ng (eds.), *Diagnostic Radiology Physics: A Handbook
  for Teachers and Students*, International Atomic Energy Agency, Vienna (2014): Sections 13.1,
  13.2.1 and 13.2.3, pp. 311, 313 and 317.
- J. C. Lacefield, "Physics of ultrasound", Chapter 12 of the same handbook: Section 12.5.3,
  "Pulsed wave Doppler", p. 305.
-/

@[expose] public section

namespace Acoustics

/-! ## A. Depth from echo time -/

/-- **Reflector depth from pulse-echo time.** For reals `c`, `t` and `d` with `0 < c`,

`t = d / c + d / c ↔ d = c * t / 2`.

Source: derived here. P. P. Urone, R. Hinrichs, *College Physics 2e*, OpenStax (2022) (the
version read), Section 17.7, Figure 17.42, write that "the time for echoes to return is directly
proportional to the distance of the reflector", and J. C. Lacefield, "Ultrasound imaging",
Chapter 13 of D. R. Dance et al. (eds.), *Diagnostic Radiology Physics: A Handbook for Teachers and
Students*, International Atomic Energy Agency (2014), Section 13.2.3, p. 317, counts "the round
trip pulse travel time to and from the maximum depth". -/
lemma pulse_echo_depth {c t d : ℝ} (hc : 0 < c) : t = d / c + d / c ↔ d = c * t / 2 := by
  have hc' : c ≠ 0 := hc.ne'
  constructor
  · rintro rfl
    field_simp
    ring
  · rintro rfl
    field_simp
    ring

end Acoustics
