/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA.UnitPreimage
public import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the RSA assumption with a uniform unit preimage

* The key with primes `5` and `7` (modulus `35`, `e = d = 5`): `11 = 5 + 7 - 1` residues are not
  coprime to `35` and `24 = φ(35)` are, so the uniform laws on `ZMod 35` and on its units are at
  statistical distance `11 / 35`. Both primes have at least `3` bits, and
  `11 / 35 < 4 / 2 ^ 3 = 1 / 2`.
* The key with primes `3` and `11` (modulus `33`, `e = 3`, `d = 7`): `residueOfUnit` answers the
  non-unit challenges `0`, `3` and `11` with cube roots, and answers a unit challenge as the
  inverter it wraps.
* The inverter `one` that always answers `1` wins the RSA-inversion experiment for the key `33`
  only on the challenge `1`, with probability `1 / 20`, and so does the unit variant; the wrapped
  inverter `residueOfUnit one` wins the standard game with probability
  `14 / 33 = 13 / 33 + (20 / 33) (1 / 20)`.
* The wrapped inverter `residueOfUnit zero`, where `zero` always answers `0`, never wins the
  RSA-inversion experiment for the key `35`, and wins the standard game with probability
  `11 / 35`, the statistical distance above, which is below the bound `4 / 2 ^ 3` of part (b).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA.UnitPreimageTests

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Cslib.Probability.PMF

/-- The key with primes `5` and `7`, modulus `35` and exponents `e = d = 5`, as `25 ≡ 1` modulo
`4` and modulo `6`. -/
def key35 : Key where
  p := 5
  q := 7
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 5
  d := 5
  hed_p := by decide
  hed_q := by decide

/-- The key with primes `3` and `11`, modulus `33` and exponents `e = 3`, `d = 7`, as `21 ≡ 1`
modulo `2` and modulo `10`. -/
def key33 : Key where
  p := 3
  q := 11
  hp := by norm_num
  hq := by norm_num
  hpq := by decide
  e := 3
  d := 7
  hed_p := by decide
  hed_q := by decide

/-! ### Counting non-units and the statistical distance -/

/-- `11 = 5 + 7 - 1` residues modulo `35` are not coprime to `35`. -/
example : (univ.filter fun a : ZMod key35.n => ¬ a.val.Coprime key35.n).card = 11 := by
  decide

/-- `24 = φ(35)` residues modulo `35` are coprime to `35`, as `card_filter_val_coprime` says. -/
example : (univ.filter fun a : ZMod key35.n => a.val.Coprime key35.n).card = 24 := by
  rw [card_filter_val_coprime]
  decide

/-- The statistical distance between the uniform laws on `ZMod 35` and on its units is
`(5 + 7 - 1) / (5 * 7) = 11 / 35`. -/
theorem dist_key35 :
    dist (uniformOfFintype (ZMod key35.n)) ((uniformOfFintype (ZMod key35.n)ˣ).map Units.val) =
      11 / 35 := by
  rw [Key.dist_uniformOfFintype_map_val_eq]
  norm_num [key35]

/-- Both primes of `key35` have at least `3` bits. -/
theorem three_le_size_key35 : 3 ≤ key35.p.size ∧ 3 ≤ key35.q.size :=
  ⟨Nat.lt_size.mpr (by norm_num [key35]), Nat.lt_size.mpr (by norm_num [key35])⟩

/-- Part (b) of the statement for `key35` and `ℓ = 3`: the distance is below `4 / 2 ^ 3`. -/
example :
    dist (uniformOfFintype (ZMod key35.n)) ((uniformOfFintype (ZMod key35.n)ˣ).map Units.val) <
      4 / 2 ^ 3 :=
  rsa_unit_preimage_variant.{0}.2.2.2.1 key35 3 three_le_size_key35.1 three_le_size_key35.2

/-- The exact distance `11 / 35` is indeed below `4 / 2 ^ 3 = 1 / 2`. -/
example : (11 / 35 : ℝ) < 4 / 2 ^ 3 := by norm_num

/-! ### The reduction on the key `33` -/

/-- The inverter that always answers `1`. -/
def one : (pk : PubKey) → ZMod pk.n → Unit → ZMod pk.n := fun _ _ _ => 1

/-- The inverter that always answers `0`. -/
def zero : (pk : PubKey) → ZMod pk.n → Unit → ZMod pk.n := fun _ _ _ => 0

/-- On the challenge `0`, which is no unit, `residueOfUnit one` returns a cube root. -/
example : runOn key33 (residueOfUnit one) 0 () ^ 3 = 0 :=
  runOn_residueOfUnit_pow_e key33 one () (by decide)

/-- On the challenge `3`, which shares the factor `3` with `33`, `residueOfUnit one` returns a
cube root, computed from the factorization `33 = 3 * 11`. -/
example : runOn key33 (residueOfUnit one) 3 () ^ 3 = 3 :=
  runOn_residueOfUnit_pow_e key33 one () (by decide)

/-- On the challenge `11`, which shares the factor `11` with `33`, `residueOfUnit one` returns a
cube root. -/
example : runOn key33 (residueOfUnit one) 11 () ^ 3 = 11 :=
  runOn_residueOfUnit_pow_e key33 one () (by decide)

/-- The pair that `residueOfUnit` computes from the challenge `3` is a nontrivial factorization
of `33`. -/
example : IsFactorization key33.n ((3 : ZMod key33.n).val.gcd key33.n,
    key33.n / (3 : ZMod key33.n).val.gcd key33.n) :=
  key33.isFactorization_gcd (by decide) (by decide)

/-- That pair is `(3, 11)`. -/
example : ((3 : ZMod key33.n).val.gcd key33.n, key33.n / (3 : ZMod key33.n).val.gcd key33.n) =
    (3, 11) := by
  decide

/-- Cube roots of `3` and `11` modulo `33` exist: `9 ^ 3 = 3` and `11 ^ 3 = 11`. -/
example : (9 : ZMod 33) ^ 3 = 3 ∧ (11 : ZMod 33) ^ 3 = 11 := by decide

/-- On the unit challenge `2`, `residueOfUnit one` answers as `one`. -/
example : runOn key33 (residueOfUnit one) 2 () = runOn key33 one 2 () :=
  runOn_residueOfUnit_of_coprime key33 one () (by decide)

/-! ### Success probabilities -/

/-- `φ(33) = 20`. -/
theorem totient_key33 : key33.n.totient = 20 := by
  rw [Key.totient_n]
  decide

/-- `φ(35) = 24`. -/
theorem totient_key35 : key35.n.totient = 24 := by
  rw [Key.totient_n]
  decide

/-- `one` wins the RSA-inversion experiment for `key33` only on the challenge `1`, with
probability `1 / φ(33) = 1 / 20`. -/
theorem winProb_rsaGame_one : winProb (rsaGame (PMF.pure key33) one) = 1 / 20 := by
  rw [winProb_rsaGame_pure, totient_key33]
  have h : (univ.filter fun ω : ZMod key33.n × Unit =>
      runOn key33 one ω.1 ω.2 ^ key33.e = ω.1 ∧ ω.1.val.Coprime key33.n).card = 1 := by
    decide
  rw [h]
  norm_num

/-- The unit variant gives `one` the same probability `1 / 20`. -/
example : winProb (rsaUnitGame (PMF.pure key33) one) = 1 / 20 := by
  rw [rsaUnitGame_eq_rsaGame, winProb_rsaGame_one]

/-- `residueOfUnit one` wins the standard game for `key33` with probability
`1 - 20 / 33 + (20 / 33) (1 / 20) = 14 / 33`: on the `13` non-units and on the challenge `1`. -/
theorem winProb_rsaResidueGame_residueOfUnit_one :
    winProb (rsaResidueGame (PMF.pure key33) (residueOfUnit one)) = 14 / 33 := by
  rw [winProb_rsaResidueGame_pure_residueOfUnit, winProb_rsaGame_one, totient_key33]
  norm_num [key33, Key.n]

/-- Part (a) of the statement for `one`: `1 / 20 ≤ 14 / 33`. -/
example : winProb (rsaGame (PMF.pure key33) one) ≤
    winProb (rsaResidueGame (PMF.pure key33) (residueOfUnit one)) :=
  rsa_unit_preimage_variant.2.1 (PMF.pure key33) one

/-- `zero` never wins the RSA-inversion experiment for `key35`: `0 ^ 5 = 0` is no unit. -/
theorem winProb_rsaGame_zero : winProb (rsaGame (PMF.pure key35) zero) = 0 := by
  rw [winProb_rsaGame_pure]
  have h : (univ.filter fun ω : ZMod key35.n × Unit =>
      runOn key35 zero ω.1 ω.2 ^ key35.e = ω.1 ∧ ω.1.val.Coprime key35.n) = ∅ := by
    refine filter_eq_empty_iff.mpr fun ω _ ⟨hw, hc⟩ => ?_
    change (0 : ZMod key35.n) ^ 5 = ω.1 at hw
    rw [zero_pow (by norm_num), eq_comm] at hw
    rw [hw] at hc
    exact absurd hc (by decide)
  rw [h, card_empty, Nat.cast_zero, zero_div]

/-- `residueOfUnit zero` never wins the RSA-inversion experiment for `key35` either: on a unit it
answers as `zero`. -/
theorem winProb_rsaGame_residueOfUnit_zero :
    winProb (rsaGame (PMF.pure key35) (residueOfUnit zero)) = 0 := by
  rw [winProb_rsaGame_pure]
  have h : (univ.filter fun ω : ZMod key35.n × Unit =>
      runOn key35 (residueOfUnit zero) ω.1 ω.2 ^ key35.e = ω.1 ∧
        ω.1.val.Coprime key35.n) = ∅ := by
    refine filter_eq_empty_iff.mpr fun ω _ ⟨hw, hc⟩ => ?_
    rw [runOn_residueOfUnit_of_coprime key35 zero ω.2 hc] at hw
    change (0 : ZMod key35.n) ^ 5 = ω.1 at hw
    rw [zero_pow (by norm_num), eq_comm] at hw
    rw [hw] at hc
    exact absurd hc (by decide)
  rw [h, card_empty, Nat.cast_zero, zero_div]

/-- `residueOfUnit zero` wins the standard game for `key35` with probability
`1 - 24 / 35 = 11 / 35`, exactly on the non-units. -/
theorem winProb_rsaResidueGame_residueOfUnit_zero :
    winProb (rsaResidueGame (PMF.pure key35) (residueOfUnit zero)) = 11 / 35 := by
  rw [winProb_rsaResidueGame_pure_residueOfUnit, winProb_rsaGame_zero, totient_key35]
  norm_num [key35, Key.n]

/-- So for the inverter `residueOfUnit zero`, the standard game exceeds the RSA-inversion
experiment by exactly the statistical distance `11 / 35`, within the bound `4 / 2 ^ 3` of part (b)
of the statement. -/
example : winProb (rsaResidueGame (PMF.pure key35) (residueOfUnit zero)) -
      winProb (rsaGame (PMF.pure key35) (residueOfUnit zero)) =
    dist (uniformOfFintype (ZMod key35.n)) ((uniformOfFintype (ZMod key35.n)ˣ).map Units.val) := by
  rw [winProb_rsaResidueGame_residueOfUnit_zero, winProb_rsaGame_residueOfUnit_zero, dist_key35,
    sub_zero]

/-- Part (b) of the statement for `residueOfUnit zero` and the point mass at `key35`. -/
example : winProb (rsaResidueGame (PMF.pure key35) (residueOfUnit zero)) ≤
    winProb (rsaGame (PMF.pure key35) (residueOfUnit zero)) + 4 / 2 ^ 3 :=
  rsa_unit_preimage_variant.2.2.2.2.1 (PMF.pure key35) 3
    (fun key hkey => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hkey
      exact hkey ▸ three_le_size_key35) _

end Cslib.Crypto.PublicKey.RSA.UnitPreimageTests
