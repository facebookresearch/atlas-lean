/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-! # T-duality of the compactified closed bosonic string spectrum -/

namespace WantedExt.Physics

/-- Fock states of 24 transverse bosonic oscillator families at total level `N`.
Each family is a partition of its level; no family can have level greater than `N`. -/
public abbrev closedStringOscillators (N : ℕ) : Type :=
  {p : (Fin 24 → Σ k : Fin (N + 1), Nat.Partition k.val) //
    ∑ i, (p i).1.val = N}

/-- Let p(k) count ordinary integer partitions of k. The single-sector degeneracy d(N) is the
coefficient of q^N in (∑_{k≥0}p(k)q^k)^24. -/
public noncomputable def closedStringOscillatorDegeneracy (N : ℕ) : ℕ :=
  (Nat.Partition.genFun (fun _ _ => (1 : ℕ)) ^ 24).coeff N

/-- A single level-one oscillator in a noncompact transverse direction. Families `0` through
`22` give the 23 physical polarizations of a massless vector in 25 dimensions; family `23`
is the compact direction. -/
public def closedStringVectorOscillator (N : ℕ) (p : closedStringOscillators N) : Prop :=
  ∃ i : Fin 23, ∀ j : Fin 24,
    (p.val j).2.parts = if j.val = i.val then {1} else 0

/-- In the light-cone spectrum of the closed bosonic string in 26 dimensions, compactified on
one spatial circle of positive radius `R`, let `α' > 0` be the inverse string tension parameter.
A label `q = ((n, w), (N, Ñ))` has integer momentum and winding numbers, natural oscillator
levels, level matching `(N : ℤ) - (Ñ : ℤ) = n * w`, and 25-dimensional mass squared
`(n / R) ^ 2 + (w * R / α') ^ 2 + (2 / α') * (N + Ñ - 2)`, with all mass arithmetic in `ℝ`.
Its multiplicity is `d N * d Ñ`, where `d` counts 24-family oscillator states and is independent
of the radius.

Swapping momentum and winding is an involutive bijection of allowed labels at `R` and
`α' / R`, preserving the oscillator levels, multiplicities and mass squared. At each pair of
oscillator levels and each mass squared, the oscillator-resolved state spaces are equivalent,
so the spectra agree with multiplicities. The momentum-winding contribution is at least
`2 * |n * w| / α'`, with equality exactly when `|n| * α' = |w| * R ^ 2`.

The four labels `±(1, 1)` at levels `(1, 0)` and `±(1, -1)` at levels `(0, 1)` are allowed and
have mass squared `(1 / R - R / α') ^ 2`. Each has 24 oscillator states, including 23 noncompact
vector polarizations, and becomes massless exactly at the positive self-dual radius `√α'`.
The unexcited zero-momentum, zero-winding state has mass squared `-4 / α'` at both radii.
The vector predicate selects the 23 noncompact transverse families and excludes the compact
family.

Source: D. Tong, *String Theory*, University of Cambridge Part III lecture notes, January 2009,
Sections 8.2–8.3, Eqs. (8.5)–(8.8), pp. 202–206, especially Section 8.2.3 for the massless vector
states, https://www.damtp.cam.ac.uk/user/tong/string/string.pdf. See also A. Giveon, M. Porrati
and E. Rabinovici, *Target space duality in string theory*, Physics Reports 244 (1994), 77–202,
doi:10.1016/0370-1573(94)90070-1. Tong gives (8.5)–(8.8) and the enhanced spin-one fields in §8.2.3.
The partition-model counts and the sharp momentum–winding bound with its equality condition are
additional targets here, not results quoted from those passages. -/
public theorem_wanted compactifiedClosedString_tDuality
    (α' R : ℝ) (hα' : 0 < α') (hR : 0 < R) :
    let Label := (ℤ × ℤ) × (ℕ × ℕ)
    let matched : Label → Prop := fun q =>
      (q.2.1 : ℤ) - (q.2.2 : ℤ) = q.1.1 * q.1.2
    let massSq : ℝ → Label → ℝ := fun r q =>
      ((q.1.1 : ℝ) / r) ^ 2 + ((q.1.2 : ℝ) * r / α') ^ 2 +
        (2 / α') * ((q.2.1 : ℝ) + (q.2.2 : ℝ) - 2)
    let d := closedStringOscillatorDegeneracy
    let multiplicity : Label → ℕ := fun q => d q.2.1 * d q.2.2
    let swap : Label → Label := fun q => ((q.1.2, q.1.1), q.2)
    let enhanced : Label → Prop := fun q =>
      q = ((1, 1), (1, 0)) ∨ q = ((-1, -1), (1, 0)) ∨
      q = ((1, -1), (0, 1)) ∨ q = ((-1, 1), (0, 1))
    let vector : (q : Label) →
        closedStringOscillators q.2.1 × closedStringOscillators q.2.2 → Prop := fun q s =>
      (closedStringVectorOscillator q.2.1 s.1 ∧ q.2.2 = 0) ∨
      (q.2.1 = 0 ∧ closedStringVectorOscillator q.2.2 s.2)
    let spectrum : ℝ → ℕ → ℕ → ℝ → Type := fun r N Ñ m =>
      {s : (ℤ × ℤ) × (closedStringOscillators N × closedStringOscillators Ñ) //
        matched (s.1, (N, Ñ)) ∧ massSq r (s.1, (N, Ñ)) = m}
    (∀ N : ℕ, Nat.card (closedStringOscillators N) = d N) ∧
    d 0 = 1 ∧ d 1 = 24 ∧
    0 < α' / R ∧
    (∀ q : Label, swap (swap q) = q ∧ (swap q).2 = q.2 ∧
      (matched (swap q) ↔ matched q) ∧ multiplicity (swap q) = multiplicity q ∧
      massSq R q = massSq (α' / R) (swap q)) ∧
    (∃ e : {q : Label // 0 < R ∧ matched q} ≃
        {q : Label // 0 < α' / R ∧ matched q},
      ∀ q, (e q).val = swap q.val) ∧
    (∀ (N Ñ : ℕ) (m : ℝ), ∃ e : spectrum R N Ñ m ≃ spectrum (α' / R) N Ñ m,
      ∀ s, (e s).val.1 = (s.val.1.2, s.val.1.1) ∧ (e s).val.2 = s.val.2) ∧
    (∀ n w : ℤ,
      (2 * |((n * w : ℤ) : ℝ)| / α' ≤
        ((n : ℝ) / R) ^ 2 + ((w : ℝ) * R / α') ^ 2) ∧
      (((n : ℝ) / R) ^ 2 + ((w : ℝ) * R / α') ^ 2 =
        2 * |((n * w : ℤ) : ℝ)| / α' ↔ |(n : ℝ)| * α' = |(w : ℝ)| * R ^ 2)) ∧
    (∀ q : Label, enhanced q →
      matched q ∧ massSq R q = (1 / R - R / α') ^ 2 ∧
      multiplicity q = 24 ∧
      Nat.card {s : closedStringOscillators q.2.1 × closedStringOscillators q.2.2 //
        vector q s} = 23 ∧
      (massSq R q = 0 ↔ R = Real.sqrt α')) ∧
    (α' / R = R ↔ R = Real.sqrt α') ∧
    (matched ((0, 0), (0, 0)) ∧ multiplicity ((0, 0), (0, 0)) = 1 ∧
      massSq R ((0, 0), (0, 0)) = -4 / α' ∧
      massSq (α' / R) ((0, 0), (0, 0)) = -4 / α')

end WantedExt.Physics
