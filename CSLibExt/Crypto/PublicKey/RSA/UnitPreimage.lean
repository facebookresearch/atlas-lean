/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Averaging
public import CSLibExt.Crypto.Framework.Negligible
public import CSLibExt.Crypto.PublicKey.Assumptions

/-!
# The RSA assumption with a uniform unit preimage

Boneh and Shoup's RSA attack game (Attack Game 10.3) gives an inverter an RSA public key `(n, e)`
and `y = x ^ e` for a uniform `x : ZMod n`, and the inverter wins when it outputs `x`. Their
Section 10.6.2 considers the variant in which `x` is a uniform unit of `ZMod n`. Here keys are
drawn from an arbitrary distribution `gen : PMF Key` on RSA keys (`Key`: distinct primes `p` and
`q`, modulus `n = p q`, and exponents `e` and `d` with `e d ≡ 1` modulo `p - 1` and modulo
`q - 1`). As in `Cslib.Crypto.PublicKey.Assumptions.rsaGame`, an inverter
`A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n` is a function of the public key, the challenge and
coins drawn uniformly from a nonempty finite type `S`.

* `rsaResidueGame gen A`: the standard game, with `x` uniform in `ZMod n`.
* `rsaUnitGame gen A`: the variant, with `x` uniform in `(ZMod n)ˣ`. It is the RSA-inversion
  experiment `rsaGame gen A`, in which `y` is a uniform unit and the inverter wins with any `e`-th
  root of `y` (`rsaUnitGame_eq_rsaGame`): the power `e` permutes the units
  (`Key.unitsPowEquiv`) and is injective on `ZMod n` (`Key.encrypt_bijective`).
* `residueOfUnit A`: Boneh and Shoup's inverter for the standard game built from an inverter `A`
  (proof of Theorem 10.5). On a challenge `y` coprime to `n` it runs `A`; on `0` it outputs `0`;
  on any other `y` it outputs what `rsaOfFactor` outputs for the pair `(g, n / g)`, where
  `g = gcd(y, n)`. For a key, this pair is a nontrivial factorization of `n`
  (`Key.isFactorization_gcd`), so the output is an `e`-th root of `y`
  (`runOn_residueOfUnit_pow_e`). With one key, `residueOfUnit A` wins the standard game with
  probability exactly `1 - φ(n) / n + φ(n) / n * Pr[A wins rsaGame]`
  (`winProb_rsaResidueGame_pure_residueOfUnit`).
* `dist_uniformOfFintype_map_val`: for `n > 0`, the uniform law on `ZMod n` and the image of the
  uniform law on `(ZMod n)ˣ` are at statistical distance `1 - φ(n) / n`. For an RSA modulus this
  is `(p + q - 1) / (p q)` (`Key.dist_uniformOfFintype_map_val_eq`), and it is less than
  `4 / 2 ^ ℓ` when both primes have at least `ℓ` bits, that is `ℓ ≤ Nat.size p` and
  `ℓ ≤ Nat.size q` (`Key.one_sub_totient_div_n_lt`).
* `rsa_unit_preimage_variant`: the unit variant is `rsaGame`. (a) For every key distribution, `A`
  wins `rsaGame` with probability at most that with which `residueOfUnit A` wins the standard game
  (Theorem 10.5); so, for every class of admissible inverter families that `residueOfUnit` maps
  into itself, the standard RSA assumption implies the unit variant. (b) When both primes have at
  least `ℓ` bits, the statistical distance above is less than `4 / 2 ^ ℓ` (Exercise 10.25). If
  every key that `gen` outputs with positive probability has primes of at least `ℓ` bits, every
  inverter wins the standard game with probability at most its probability of winning `rsaGame`
  plus `4 / 2 ^ ℓ` (Exercise 10.26). So if, for every security parameter `k`, every key that
  `gen k` outputs with positive probability has primes of at least `k` bits, the unit variant
  implies the standard RSA assumption for every class of admissible inverter families.

**Efficiency.** Inverters are arbitrary functions of their inputs and coins, with no cost model;
"efficient" enters only through the class of admissible inverter families, which is a parameter
(`Cslib.Crypto.Framework.AsymptoticallySecure`). It is not proved that `residueOfUnit A` is
efficient when `A` is: in (a) this is the hypothesis that the admissible class is closed under
`residueOfUnit`. In (b) the reduction is the identity, and no such hypothesis is needed.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 10.3 (Attack Game 10.3, Definition 10.5), Section 10.6.2 (Theorem 10.5) and
  Section 10.11 (Exercises 10.25 and 10.26).
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

open Finset Cslib.Crypto.Framework Assumptions
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open scoped Cslib.Probability.PMF

universe u

/-! ### Residues coprime to the modulus -/

section Counting

variable {n : ℕ} [NeZero n]

-- The residues coprime to `n` are the units of `ZMod n`; there are `φ n` of them.
theorem card_filter_val_coprime :
    (univ.filter fun a : ZMod n => a.val.Coprime n).card = n.totient := by
  rw [← ZMod.card_units_eq_totient, ← card_univ]
  symm
  refine card_bij (fun u _ => (u : ZMod n)) (fun u _ => ?_) (fun u _ v _ h => Units.ext h) ?_
  · simpa using ZMod.val_coe_unit_coprime u
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    exact ⟨ZMod.unitOfCoprime a.val ha, mem_univ _, by
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]⟩

variable {S : Type*} [Fintype S]

-- Pairs over the unit group correspond to the pairs whose first coordinate is coprime to `n`.
theorem card_filter_units_prod (P : ZMod n → S → Prop) [∀ y s, Decidable (P y s)] :
    (univ.filter fun ω : (ZMod n)ˣ × S => P ω.1 ω.2).card =
      (univ.filter fun ω : ZMod n × S => P ω.1 ω.2 ∧ ω.1.val.Coprime n).card := by
  refine card_bij (fun ω _ => ((ω.1 : ZMod n), ω.2)) (fun ω hω => ?_) (fun ω _ ω' _ h => ?_) ?_
  · simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact ⟨hω, ZMod.val_coe_unit_coprime ω.1⟩
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (Units.ext h.1) h.2
  · intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    refine ⟨(ZMod.unitOfCoprime ω.1.val hω.2, ω.2), ?_, ?_⟩
    · simpa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] using hω.1
    · simp [ZMod.coe_unitOfCoprime]

-- `φ n * |S|` of the pairs `(y, s)` have `y` coprime to `n`.
theorem card_filter_coprime_prod :
    (univ.filter fun ω : ZMod n × S => ω.1.val.Coprime n).card = n.totient * Fintype.card S := by
  have h := card_filter_units_prod (n := n) (S := S) fun _ _ => True
  simp only [filter_true, card_univ, true_and, Fintype.card_prod,
    ZMod.card_units_eq_totient] at h
  exact h.symm

-- The image in `ZMod n` of the uniform law on `(ZMod n)ˣ` gives each unit mass `1 / φ n`.
theorem map_val_uniformOfFintype_apply (a : ZMod n) :
    ((uniformOfFintype (ZMod n)ˣ).map Units.val) a =
      if a.val.Coprime n then (n.totient : ENNReal)⁻¹ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  split_ifs with ha
  · rw [Finset.sum_eq_single (ZMod.unitOfCoprime a.val ha)]
    · simp [ZMod.coe_unitOfCoprime, ZMod.card_units_eq_totient]
    · intro u _ hu
      refine ite_eq_right fun h => hu (Units.ext ?_)
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val, h]
    · simp
  · refine Finset.sum_eq_zero fun u _ => ite_eq_right fun h => ha ?_
    rw [h]
    exact ZMod.val_coe_unit_coprime u

-- The uniform law on `ZMod n` and the image of the uniform law on `(ZMod n)ˣ` are at
-- statistical distance `1 - φ n / n`, the fraction of residues that are not units.
theorem dist_uniformOfFintype_map_val :
    dist (uniformOfFintype (ZMod n)) ((uniformOfFintype (ZMod n)ˣ).map Units.val) =
      1 - (n.totient : ℝ) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hφ : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hφn : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hterm : ∀ a : ZMod n, |((uniformOfFintype (ZMod n)) a).toReal -
      (((uniformOfFintype (ZMod n)ˣ).map Units.val) a).toReal| =
        if a.val.Coprime n then 1 / (n.totient : ℝ) - 1 / n else 1 / n := by
    intro a
    rw [map_val_uniformOfFintype_apply, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
    split_ifs with ha
    · rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        abs_sub_comm, abs_of_nonneg, one_div, one_div]
      rw [sub_nonneg]
      exact inv_anti₀ hφ hφn
    · simp [abs_of_pos hn]
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)))
    fun a : ZMod n => a.val.Coprime n
  rw [card_filter_val_coprime, card_univ, ZMod.card] at hsplit
  have hcompl : (((univ : Finset (ZMod n)).filter fun a => ¬ a.val.Coprime n).card : ℝ) =
      n - n.totient := by
    have := congrArg (Nat.cast : ℕ → ℝ) hsplit
    push_cast at this
    linarith
  rw [Cslib.Probability.PMF.dist_eq]
  simp_rw [hterm]
  rw [Finset.sum_ite, sum_const, sum_const, card_filter_val_coprime, nsmul_eq_mul, nsmul_eq_mul,
    hcompl]
  field_simp
  ring

end Counting

/-! ### Facts about one key -/

-- If `p > 0` has at least `ℓ` bits, then `2 ^ ℓ ≤ 2 p`.
private theorem two_pow_le_two_mul_of_le_size {p ℓ : ℕ} (hp : 0 < p) (hℓ : ℓ ≤ p.size) :
    2 ^ ℓ ≤ 2 * p := by
  rcases ℓ with _ | ℓ
  · simp only [pow_zero]
    omega
  · rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.lt_size.mp (by omega))

namespace Key

variable (key : Key)

-- The `e`-th power permutes the units of `ZMod n`; the `d`-th power is its inverse.
def unitsPowEquiv : (ZMod key.n)ˣ ≃ (ZMod key.n)ˣ where
  toFun u := u ^ key.e
  invFun u := u ^ key.d
  left_inv u := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, key.pow_ed]
  right_inv u := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm key.d key.e,
      key.pow_ed]

-- The `e`-th power is injective on `ZMod n`.
theorem pow_e_inj {x y : ZMod key.n} : x ^ key.e = y ^ key.e ↔ x = y :=
  key.encrypt_bijective.injective.eq_iff

-- The public exponent is positive.
theorem e_ne_zero : key.e ≠ 0 := fun h => by
  have := key.one_le_ed
  rw [h, zero_mul] at this
  omega

-- The totient of an RSA modulus is `(p - 1) (q - 1)`.
theorem totient_n : key.n.totient = (key.p - 1) * (key.q - 1) := by
  rw [Key.n, Nat.totient_mul key.coprime, Nat.totient_prime key.hp, Nat.totient_prime key.hq]

-- The fraction of residues of an RSA modulus that are not units is `(p + q - 1) / (p q)`.
theorem one_sub_totient_div_n :
    1 - (key.n.totient : ℝ) / key.n = ((key.p : ℝ) + key.q - 1) / (key.p * key.q) := by
  have hp := key.hp.two_le
  have hq := key.hq.two_le
  have hP : (0 : ℝ) < key.p := by positivity
  have hQ : (0 : ℝ) < key.q := by positivity
  rw [totient_n, Key.n, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ key.p),
    Nat.cast_sub (by omega : 1 ≤ key.q), Nat.cast_one]
  field_simp
  ring

-- If both primes have at least `ℓ` bits, fewer than a fraction `4 / 2 ^ ℓ` of the residues are
-- not units.
theorem one_sub_totient_div_n_lt {ℓ : ℕ} (hp : ℓ ≤ key.p.size) (hq : ℓ ≤ key.q.size) :
    1 - (key.n.totient : ℝ) / key.n < 4 / 2 ^ ℓ := by
  have hp2 := key.hp.two_le
  have hq2 := key.hq.two_le
  have h1 : (2 : ℝ) ^ ℓ ≤ 2 * key.p := by
    exact_mod_cast two_pow_le_two_mul_of_le_size (by omega) hp
  have h2 : (2 : ℝ) ^ ℓ ≤ 2 * key.q := by
    exact_mod_cast two_pow_le_two_mul_of_le_size (by omega) hq
  have h3 : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have hP : (2 : ℝ) ≤ key.p := by exact_mod_cast hp2
  have hQ : (2 : ℝ) ≤ key.q := by exact_mod_cast hq2
  rw [one_sub_totient_div_n, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ key.q),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ key.p)]

-- The statistical distance between the uniform laws on `ZMod n` and on `(ZMod n)ˣ`, for an
-- RSA modulus `n = p q`, is `(p + q - 1) / (p q)`.
theorem dist_uniformOfFintype_map_val_eq :
    dist (uniformOfFintype (ZMod key.n)) ((uniformOfFintype (ZMod key.n)ˣ).map Units.val) =
      ((key.p : ℝ) + key.q - 1) / (key.p * key.q) := by
  rw [dist_uniformOfFintype_map_val, one_sub_totient_div_n]

-- If `y ≠ 0` is not coprime to `n`, then `gcd(y, n)` and `n / gcd(y, n)` factor `n`.
theorem isFactorization_gcd {y : ZMod key.n} (hy : ¬ y.val.Coprime key.n) (h0 : y ≠ 0) :
    IsFactorization key.n (y.val.gcd key.n, key.n / y.val.gcd key.n) := by
  have hn := key.n_pos
  have hdvd : y.val.gcd key.n ∣ key.n := Nat.gcd_dvd_right _ _
  have hg0 : y.val.gcd key.n ≠ 0 := fun h => by
    rw [Nat.gcd_eq_zero_iff] at h
    omega
  have hg1 : y.val.gcd key.n ≠ 1 := hy
  have hgn : y.val.gcd key.n ≠ key.n := fun h => h0 <| (ZMod.val_eq_zero y).mp <| by
    have hd := Nat.gcd_dvd_left y.val key.n
    rw [h] at hd
    exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt y)
  have hmul := Nat.mul_div_cancel' hdvd
  have hle := Nat.le_of_dvd hn hdvd
  refine ⟨hmul, lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hg0) (Ne.symm hg1), ?_⟩
  have hq0 : key.n / y.val.gcd key.n ≠ 0 := (Nat.div_pos hle (Nat.pos_of_ne_zero hg0)).ne'
  have hq1 : key.n / y.val.gcd key.n ≠ 1 := fun h => hgn (by rw [h, mul_one] at hmul; exact hmul)
  exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hq0) (Ne.symm hq1)

end Key

/-! ### The reduction -/

section Inverters

variable {S : Type u}

-- An inverter run against the public key of `key`, as a map on `ZMod key.n`.
def runOn (key : Key) (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n) :
    ZMod key.n → S → ZMod key.n :=
  A key.publicKey

-- Boneh and Shoup's inverter for the standard game built from an inverter `A` for the unit
-- variant (proof of Theorem 10.5): on a challenge `y` coprime to `n` it runs `A`; on `y = 0` it
-- outputs `0`; on any other `y`, `g = gcd(y, n)` is a nontrivial factor of `n`, and it outputs the
-- answer of `rsaOfFactor` for the factorization `(g, n / g)`, which is an `e`-th root of `y`.
def residueOfUnit (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n) :
    (pk : PubKey) → ZMod pk.n → S → ZMod pk.n := fun pk y s =>
  if y.val.Coprime pk.n then A pk y s
  else if y = 0 then 0
  else rsaOfFactor (fun _ _ => (y.val.gcd pk.n, pk.n / y.val.gcd pk.n)) pk y s

variable (key : Key) (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n)

-- On a challenge coprime to `n`, `residueOfUnit A` answers as `A` does.
theorem runOn_residueOfUnit_of_coprime (s : S) {y : ZMod key.n} (hy : y.val.Coprime key.n) :
    runOn key (residueOfUnit A) y s = runOn key A y s :=
  ite_eq_left hy

-- On a challenge not coprime to `n`, `residueOfUnit A` returns an `e`-th root of it.
theorem runOn_residueOfUnit_pow_e (s : S) {y : ZMod key.n} (hy : ¬ y.val.Coprime key.n) :
    runOn key (residueOfUnit A) y s ^ key.e = y := by
  by_cases h0 : y = 0
  · have h : runOn key (residueOfUnit A) y s = 0 := (ite_eq_right hy).trans (ite_eq_left h0)
    rw [h, h0, zero_pow key.e_ne_zero]
  · have h : runOn key (residueOfUnit A) y s =
        rsaOfFactor (fun _ _ => (y.val.gcd key.n, key.n / y.val.gcd key.n)) key.publicKey y s :=
      (ite_eq_right hy).trans (ite_eq_right h0)
    rw [h]
    exact rsaOfFactor_pow_e _ key s (key.isFactorization_gcd hy h0) y

end Inverters

/-! ### The two games -/

section Games

variable {S : Type u} [Fintype S] [Nonempty S]

-- Boneh and Shoup's RSA attack game (Attack Game 10.3), for keys drawn from `gen`: a key, a
-- uniform preimage `x : ZMod n` and uniform coins `s` are drawn, the inverter receives the public
-- key `(n, e)` and `y = x ^ e`, and the game outputs `1` when the inverter outputs `x`.
noncomputable def rsaResidueGame (gen : PMF Key)
    (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n) : PMF Bool :=
  gen.bind fun key => (uniformOfFintype (ZMod key.n × S)).map fun ω =>
    decide ((show ZMod key.n from A key.publicKey (ω.1 ^ key.e) ω.2) = ω.1)

-- The same game with a uniform unit preimage `x : (ZMod n)ˣ` (Boneh and Shoup, Section 10.6.2).
noncomputable def rsaUnitGame (gen : PMF Key)
    (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n) : PMF Bool :=
  gen.bind fun key => (uniformOfFintype ((ZMod key.n)ˣ × S)).map fun ω =>
    decide ((show ZMod key.n from A key.publicKey ((ω.1 : ZMod key.n) ^ key.e) ω.2) = ω.1)

variable (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n)

-- Each game draws a key from `gen` and then runs the game with that key.
theorem rsaResidueGame_eq_bind_pure (gen : PMF Key) :
    rsaResidueGame gen A = gen.bind fun key => rsaResidueGame (PMF.pure key) A := by
  simp only [rsaResidueGame, PMF.pure_bind]

theorem rsaUnitGame_eq_bind_pure (gen : PMF Key) :
    rsaUnitGame gen A = gen.bind fun key => rsaUnitGame (PMF.pure key) A := by
  simp only [rsaUnitGame, PMF.pure_bind]

theorem rsaGame_eq_bind_pure (gen : PMF Key) :
    rsaGame gen A = gen.bind fun key => rsaGame (PMF.pure key) A := by
  simp only [rsaGame, PMF.pure_bind]

-- With one key, the games in terms of `runOn`.
theorem rsaResidueGame_pure (key : Key) :
    rsaResidueGame (PMF.pure key) A = (uniformOfFintype (ZMod key.n × S)).map fun ω =>
      decide (runOn key A (ω.1 ^ key.e) ω.2 = ω.1) := by
  rw [rsaResidueGame, PMF.pure_bind]
  rfl

theorem rsaUnitGame_pure (key : Key) :
    rsaUnitGame (PMF.pure key) A = (uniformOfFintype ((ZMod key.n)ˣ × S)).map fun ω =>
      decide (runOn key A ((ω.1 : ZMod key.n) ^ key.e) ω.2 = ω.1) := by
  rw [rsaUnitGame, PMF.pure_bind]
  rfl

theorem rsaGame_pure (key : Key) :
    rsaGame (PMF.pure key) A = (uniformOfFintype ((ZMod key.n)ˣ × S)).map fun ω =>
      decide (runOn key A ω.1 ω.2 ^ key.e = ω.1) := by
  rw [rsaGame, PMF.pure_bind]
  rfl

-- The unit variant is the RSA-inversion experiment: `y = x ^ e` is a uniform unit when `x` is,
-- and an output is `x` exactly when it is an `e`-th root of `y`.
theorem rsaUnitGame_eq_rsaGame (gen : PMF Key) : rsaUnitGame gen A = rsaGame gen A := by
  rw [rsaUnitGame_eq_bind_pure, rsaGame_eq_bind_pure]
  congr 1
  funext key
  rw [rsaUnitGame_pure, rsaGame_pure]
  conv_rhs => rw [← uniformOfFintype_map_equiv (key.unitsPowEquiv.prodCongr (Equiv.refl S))]
  rw [PMF.map_comp]
  congr 1
  funext ω
  change _ = decide (runOn key A ((ω.1 ^ key.e : (ZMod key.n)ˣ) : ZMod key.n) ω.2 ^ key.e =
    ((ω.1 ^ key.e : (ZMod key.n)ˣ) : ZMod key.n))
  rw [Units.val_pow_eq_pow_val]
  exact decide_eq_decide.mpr key.pow_e_inj.symm

-- In the standard game `y = x ^ e` is uniform in `ZMod n`, as `x` is, so with one key the
-- inverter wins with the probability that it returns an `e`-th root of a uniform `y`.
theorem winProb_rsaResidueGame_pure (key : Key) :
    winProb (rsaResidueGame (PMF.pure key) A) =
      (univ.filter fun ω : ZMod key.n × S => runOn key A ω.1 ω.2 ^ key.e = ω.1).card /
        (key.n * Fintype.card S) := by
  have hcard : (univ.filter fun ω : ZMod key.n × S => runOn key A (ω.1 ^ key.e) ω.2 = ω.1).card =
      (univ.filter fun ω : ZMod key.n × S => runOn key A ω.1 ω.2 ^ key.e = ω.1).card := by
    refine card_nbij' (fun ω => (ω.1 ^ key.e, ω.2)) (fun ω => (ω.1 ^ key.d, ω.2)) ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      have h1 : (ω.1 ^ key.d) ^ key.e = ω.1 := by rw [← pow_mul, mul_comm, key.pow_ed]
      rw [h1]
      exact key.pow_e_inj.mp (hω.trans h1.symm)
    · intro ω _
      simp only [← pow_mul, key.pow_ed]
    · intro ω _
      simp only [← pow_mul, mul_comm key.d key.e, key.pow_ed]
  rw [rsaResidueGame_pure, winProb_map_uniform]
  simp only [decide_eq_true_eq]
  rw [hcard, Fintype.card_prod, ZMod.card, Nat.cast_mul]

-- With one key, the RSA-inversion experiment is won with the probability that the inverter
-- returns an `e`-th root of a uniform `y` coprime to `n`.
theorem winProb_rsaGame_pure (key : Key) :
    winProb (rsaGame (PMF.pure key) A) =
      (univ.filter fun ω : ZMod key.n × S =>
          runOn key A ω.1 ω.2 ^ key.e = ω.1 ∧ ω.1.val.Coprime key.n).card /
        (key.n.totient * Fintype.card S) := by
  rw [rsaGame_pure, winProb_map_uniform]
  simp only [decide_eq_true_eq]
  rw [card_filter_units_prod (fun y s => runOn key A y s ^ key.e = y), Fintype.card_prod,
    ZMod.card_units_eq_totient, Nat.cast_mul]

-- The pairs on which an inverter wins split by whether the challenge is coprime to `n`.
private theorem card_filter_eq_add_card_filter {α : Type*} [Fintype α] (W c : α → Prop)
    [DecidablePred W] [DecidablePred c] :
    (univ.filter W).card =
      (univ.filter fun a => W a ∧ c a).card + (univ.filter fun a => W a ∧ ¬ c a).card := by
  rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not]

-- With one key, `residueOfUnit A` wins the standard game with probability exactly
-- `1 - φ(n) / n + φ(n) / n * Pr[A wins rsaGame]`: it wins on every challenge that is not a unit,
-- and on the units it is `A`.
theorem winProb_rsaResidueGame_pure_residueOfUnit (key : Key) :
    winProb (rsaResidueGame (PMF.pure key) (residueOfUnit A)) =
      1 - (key.n.totient : ℝ) / key.n +
        key.n.totient / key.n * winProb (rsaGame (PMF.pure key) A) := by
  rw [winProb_rsaResidueGame_pure, winProb_rsaGame_pure,
    card_filter_eq_add_card_filter _ fun ω : ZMod key.n × S => ω.1.val.Coprime key.n]
  have h1 : (univ.filter fun ω : ZMod key.n × S =>
        runOn key (residueOfUnit A) ω.1 ω.2 ^ key.e = ω.1 ∧ ω.1.val.Coprime key.n) =
      univ.filter fun ω : ZMod key.n × S =>
        runOn key A ω.1 ω.2 ^ key.e = ω.1 ∧ ω.1.val.Coprime key.n := by
    refine filter_congr fun ω _ => ⟨fun ⟨h, hc⟩ => ⟨?_, hc⟩, fun ⟨h, hc⟩ => ⟨?_, hc⟩⟩
    · rwa [runOn_residueOfUnit_of_coprime key A ω.2 hc] at h
    · rwa [runOn_residueOfUnit_of_coprime key A ω.2 hc]
  have h2 : (univ.filter fun ω : ZMod key.n × S =>
        runOn key (residueOfUnit A) ω.1 ω.2 ^ key.e = ω.1 ∧ ¬ ω.1.val.Coprime key.n) =
      univ.filter fun ω : ZMod key.n × S => ¬ ω.1.val.Coprime key.n :=
    filter_congr fun ω _ => ⟨fun h => h.2, fun hc => ⟨runOn_residueOfUnit_pow_e key A ω.2 hc, hc⟩⟩
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod key.n × S)))
    fun ω => ω.1.val.Coprime key.n
  rw [card_filter_coprime_prod, card_univ, Fintype.card_prod, ZMod.card] at h3
  have hK : ((univ.filter fun ω : ZMod key.n × S => ¬ ω.1.val.Coprime key.n).card : ℝ) =
      key.n * Fintype.card S - key.n.totient * Fintype.card S := by
    have := congrArg (Nat.cast : ℕ → ℝ) h3
    push_cast at this
    linarith
  have hn : (0 : ℝ) < key.n := by exact_mod_cast key.n_pos
  have hφ : (0 : ℝ) < key.n.totient := by exact_mod_cast Nat.totient_pos.mpr key.n_pos
  have hC : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [h1, h2, Nat.cast_add, hK]
  field_simp
  ring

-- With one key, an inverter wins the standard game with probability at most its probability of
-- winning the RSA-inversion experiment plus the fraction `1 - φ(n) / n` of non-units.
theorem winProb_rsaResidueGame_pure_le (key : Key) :
    winProb (rsaResidueGame (PMF.pure key) A) ≤
      winProb (rsaGame (PMF.pure key) A) + (1 - (key.n.totient : ℝ) / key.n) := by
  rw [winProb_rsaResidueGame_pure, winProb_rsaGame_pure,
    card_filter_eq_add_card_filter _ fun ω : ZMod key.n × S => ω.1.val.Coprime key.n]
  have hV : (univ.filter fun ω : ZMod key.n × S =>
        runOn key A ω.1 ω.2 ^ key.e = ω.1 ∧ ¬ ω.1.val.Coprime key.n).card ≤
      (univ.filter fun ω : ZMod key.n × S => ¬ ω.1.val.Coprime key.n).card :=
    card_le_card fun ω hω => by
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      exact hω.2
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (ZMod key.n × S)))
    fun ω => ω.1.val.Coprime key.n
  rw [card_filter_coprime_prod, card_univ, Fintype.card_prod, ZMod.card] at h3
  have hK : ((univ.filter fun ω : ZMod key.n × S => ¬ ω.1.val.Coprime key.n).card : ℝ) =
      key.n * Fintype.card S - key.n.totient * Fintype.card S := by
    have := congrArg (Nat.cast : ℕ → ℝ) h3
    push_cast at this
    linarith
  have hn : (0 : ℝ) < key.n := by exact_mod_cast key.n_pos
  have hφ : (0 : ℝ) < key.n.totient := by exact_mod_cast Nat.totient_pos.mpr key.n_pos
  have hC : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hφn : (key.n.totient : ℝ) ≤ key.n := by exact_mod_cast Nat.totient_le _
  have hVR : ((univ.filter fun ω : ZMod key.n × S =>
        runOn key A ω.1 ω.2 ^ key.e = ω.1 ∧ ¬ ω.1.val.Coprime key.n).card : ℝ) ≤
      key.n * Fintype.card S - key.n.totient * Fintype.card S := by
    rw [← hK]
    exact_mod_cast hV
  set U := (univ.filter fun ω : ZMod key.n × S =>
    runOn key A ω.1 ω.2 ^ key.e = ω.1 ∧ ω.1.val.Coprime key.n).card
  set V := (univ.filter fun ω : ZMod key.n × S =>
    runOn key A ω.1 ω.2 ^ key.e = ω.1 ∧ ¬ ω.1.val.Coprime key.n).card
  rw [Nat.cast_add]
  calc ((U : ℝ) + V) / (key.n * Fintype.card S)
      ≤ (U + (key.n * Fintype.card S - key.n.totient * Fintype.card S)) /
          (key.n * Fintype.card S) := by gcongr
    _ = U / (key.n * Fintype.card S) + (1 - key.n.totient / key.n) := by field_simp
    _ ≤ U / (key.n.totient * Fintype.card S) + (1 - key.n.totient / key.n) := by gcongr

-- **Boneh and Shoup, Theorem 10.5**: for every key distribution, `residueOfUnit A` wins the
-- standard game at least as often as `A` wins the RSA-inversion experiment.
theorem winProb_rsaGame_le_residueOfUnit (gen : PMF Key) :
    winProb (rsaGame gen A) ≤ winProb (rsaResidueGame gen (residueOfUnit A)) := by
  rw [rsaGame_eq_bind_pure, rsaResidueGame_eq_bind_pure]
  refine (winProb_bind_le gen _ _ le_rfl fun key _ => ?_).trans_eq (add_zero _)
  rw [add_zero, winProb_rsaResidueGame_pure_residueOfUnit]
  have hP := winProb_le_one (rsaGame (PMF.pure key) A)
  have hn : (0 : ℝ) < key.n := by exact_mod_cast key.n_pos
  have ht : (key.n.totient : ℝ) / key.n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le _) hn.le
  have ht0 : 0 ≤ (key.n.totient : ℝ) / key.n := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hP)]

-- **Boneh and Shoup, Exercise 10.26**: if every key the distribution can output has primes of
-- at least `ℓ` bits, an inverter's success probability in the standard game exceeds its success
-- probability in the RSA-inversion experiment by at most `4 / 2 ^ ℓ`.
theorem winProb_rsaResidueGame_le (gen : PMF Key) {ℓ : ℕ}
    (hgen : ∀ key ∈ gen.support, ℓ ≤ key.p.size ∧ ℓ ≤ key.q.size) :
    winProb (rsaResidueGame gen A) ≤ winProb (rsaGame gen A) + 4 / 2 ^ ℓ := by
  rw [rsaResidueGame_eq_bind_pure, rsaGame_eq_bind_pure]
  refine winProb_bind_le gen _ _ (by positivity) fun key hkey => ?_
  have := key.one_sub_totient_div_n_lt (hgen key hkey).1 (hgen key hkey).2
  linarith [winProb_rsaResidueGame_pure_le A key]

end Games

/-! ### Asymptotic statements -/

-- `4 / 2 ^ k` is negligible.
theorem negligibleAdv_four_div_two_pow : NegligibleAdv fun k : ℕ => (4 : ℝ) / 2 ^ k := by
  refine NegligibleAdv.of_superpolynomialDecay fun c => ?_
  have h := (tendsto_pow_const_div_const_pow_of_one_lt c (by norm_num : (1 : ℝ) < 2)).const_mul 4
  rw [mul_zero] at h
  refine h.congr fun k => ?_
  simp only
  ring

section Asymptotic

variable {S : ℕ → Type u} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] (gen : ℕ → PMF Key)

-- (a) asymptotically: for every admissible class closed under `residueOfUnit`, the standard RSA
-- assumption implies the unit variant.
theorem asymptoticallySecure_rsaGame_of_rsaResidueGame
    (Adm : ((k : ℕ) → (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) → Prop)
    (hAdm : ∀ A, Adm A → Adm fun k => residueOfUnit (A k))
    (h : AsymptoticallySecure (fun k (B : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
      winProb (rsaResidueGame (gen k) B)) Adm) :
    AsymptoticallySecure (fun k (A : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
      winProb (rsaGame (gen k) A)) Adm :=
  AsymptoticallySecure.of_reduction (fun A k => residueOfUnit (A k)) hAdm negligibleAdv_zero
    (fun A _ k => (winProb_rsaGame_le_residueOfUnit (A k) (gen k)).trans_eq (add_zero _).symm) h

-- (b) asymptotically: if at security parameter `k` both primes have at least `k` bits, the unit
-- variant implies the standard RSA assumption, for every admissible class.
theorem asymptoticallySecure_rsaResidueGame_of_rsaGame
    (hgen : ∀ k, ∀ key ∈ (gen k).support, k ≤ key.p.size ∧ k ≤ key.q.size)
    (Adm : ((k : ℕ) → (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) → Prop)
    (h : AsymptoticallySecure (fun k (A : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
      winProb (rsaGame (gen k) A)) Adm) :
    AsymptoticallySecure (fun k (A : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
      winProb (rsaResidueGame (gen k) A)) Adm :=
  AsymptoticallySecure.of_reduction id (fun _ hA => hA) negligibleAdv_four_div_two_pow
    (fun A _ k => winProb_rsaResidueGame_le (A k) (gen k) (hgen k)) h

end Asymptotic

/-! ### The statement -/

/-- **The RSA assumption with a uniform unit preimage.** Keys are drawn from a distribution on RSA
keys (distinct primes $p$ and $q$, modulus $N = pq$, exponents $e$ and $d$ with $ed \equiv 1$
modulo $p - 1$ and modulo $q - 1$). An inverter is a function of the public key $(N, e)$, a
challenge $y \in \mathbb{Z}_N$ and coins drawn uniformly from a nonempty finite type. In the
standard RSA game (`rsaResidueGame`), $y = x^e$ for a uniform $x \in \mathbb{Z}_N$, and the
inverter wins when it outputs $x$; in the unit variant (`rsaUnitGame`), $x$ is uniform in the
units $\mathbb{Z}_N^*$ instead. Then:

* The unit variant is the RSA-inversion experiment (`rsaGame`), whose challenge is a uniform unit
  $y$ and which the inverter wins with any $x$ such that $x^e = y$.
* (a) For every key distribution and every inverter $A$, the inverter `residueOfUnit A` wins the
  standard game with at least the probability with which $A$ wins the RSA-inversion experiment.
  On a challenge $y$ with $\gcd(y, N) = 1$ it runs $A$; on $y = 0$ it outputs $0$; on any other
  $y$ it outputs what `rsaOfFactor` outputs for the pair $(g, N/g)$, where $g = \gcd(y, N)$.
  Hence, for every family of key distributions indexed by a security parameter $k$, every family
  of coin types and every class of admissible inverter families that $A \mapsto$
  `residueOfUnit A` maps into itself: if every admissible family has negligible success
  probability in the standard game, then every admissible family has negligible success
  probability in the RSA-inversion experiment.
* (b) If both primes have at least $\ell$ bits ($\ell \le$ `Nat.size p` and
  $\ell \le$ `Nat.size q`), the uniform law on $\mathbb{Z}_N$ and the image of the uniform law on
  $\mathbb{Z}_N^*$ are at statistical distance less than $4/2^\ell$. If every key that the
  distribution outputs with positive probability has primes of at least $\ell$ bits, then every
  inverter's success probability in the standard game is at most its success probability in the
  RSA-inversion experiment plus $4/2^\ell$. Hence, for every family of key distributions indexed
  by a security parameter $k$ such that every key that the $k$-th distribution outputs with
  positive probability has primes of at least $k$ bits, every family of coin types and every
  class of admissible inverter families: if every admissible family has negligible success
  probability in the RSA-inversion experiment, then every admissible family has negligible
  success probability in the standard game.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Attack Game 10.3 (Section 10.3), Theorem 10.5 (Section 10.6.2) and Exercises 10.25 and 10.26
(Section 10.11). -/
theorem rsa_unit_preimage_variant :
    (∀ {S : Type u} [Fintype S] [Nonempty S] (gen : PMF Key)
        (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n), rsaUnitGame gen A = rsaGame gen A) ∧
    (∀ {S : Type u} [Fintype S] [Nonempty S] (gen : PMF Key)
        (A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n),
        winProb (rsaGame gen A) ≤ winProb (rsaResidueGame gen (residueOfUnit A))) ∧
    (∀ {S : ℕ → Type u} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] (gen : ℕ → PMF Key)
        (Adm : ((k : ℕ) → (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) → Prop),
        (∀ A, Adm A → Adm fun k => residueOfUnit (A k)) →
        AsymptoticallySecure (fun k (B : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
          winProb (rsaResidueGame (gen k) B)) Adm →
        AsymptoticallySecure (fun k (A : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
          winProb (rsaGame (gen k) A)) Adm) ∧
    (∀ (key : Key) (ℓ : ℕ), ℓ ≤ key.p.size → ℓ ≤ key.q.size →
        dist (uniformOfFintype (ZMod key.n)) ((uniformOfFintype (ZMod key.n)ˣ).map Units.val) <
          4 / 2 ^ ℓ) ∧
    (∀ {S : Type u} [Fintype S] [Nonempty S] (gen : PMF Key) (ℓ : ℕ),
        (∀ key ∈ gen.support, ℓ ≤ key.p.size ∧ ℓ ≤ key.q.size) →
        ∀ A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n,
          winProb (rsaResidueGame gen A) ≤ winProb (rsaGame gen A) + 4 / 2 ^ ℓ) ∧
    (∀ {S : ℕ → Type u} [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] (gen : ℕ → PMF Key),
        (∀ k, ∀ key ∈ (gen k).support, k ≤ key.p.size ∧ k ≤ key.q.size) →
        ∀ Adm : ((k : ℕ) → (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) → Prop,
          AsymptoticallySecure (fun k (A : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
            winProb (rsaGame (gen k) A)) Adm →
          AsymptoticallySecure (fun k (A : (pk : PubKey) → ZMod pk.n → S k → ZMod pk.n) =>
            winProb (rsaResidueGame (gen k) A)) Adm) :=
  ⟨fun gen A => rsaUnitGame_eq_rsaGame A gen,
    fun gen A => winProb_rsaGame_le_residueOfUnit A gen,
    fun gen Adm hAdm h => asymptoticallySecure_rsaGame_of_rsaResidueGame gen Adm hAdm h,
    fun key _ hp hq => by
      rw [dist_uniformOfFintype_map_val]
      exact key.one_sub_totient_div_n_lt hp hq,
    fun gen _ hgen A => winProb_rsaResidueGame_le A gen hgen,
    fun gen hgen Adm h => asymptoticallySecure_rsaResidueGame_of_rsaGame gen hgen Adm h⟩

end Cslib.Crypto.PublicKey.RSA
