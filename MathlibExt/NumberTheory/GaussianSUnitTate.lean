/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
import MathlibExt.NumberTheory.GaussianIntSplitPrimes
import MathlibExt.NumberTheory.GaussianIntPrimeClassification
import Mathlib.Tactic

/-!
# Two norm quotients for Gaussian S-units

## References

* J. S. Milne, *Class Field Theory*, VII, Proposition 3.1.
-/
namespace GaussianInt
noncomputable section
open scoped ComplexConjugate
private abbrev G :=
  GaussianInt

private def j : ℂˣ :=
  Units.mk0 Complex.I Complex.I_ne_zero

private def ofG (a : G) (h : a ≠ 0) : ℂˣ :=
  Units.mk0 (a : ℂ) ((map_ne_zero_iff _ toComplex_injective).mpr h)

private def pin (p : ℕ) [Fact p.Prime] :=
  ofG (p : G) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

private def integral (z : ℂ) :=
  ∃ a : G, (a : ℂ) = z

private def nu (p : ℕ) (z : ℂ) :=
  ∃ n : ℕ, integral (z * (p : ℂ) ^ n)

private lemma nuOne (p : ℕ) : nu p 1 :=
  ⟨0, 1, by simp⟩

private lemma nuMul {p : ℕ} {z w : ℂ} (h : nu p z) (k : nu p w) : nu p (z * w) := by
  obtain ⟨n, a, ha⟩ := h; obtain ⟨m, b, hb⟩ := k; use n + m, a * b
  rw [toComplex_mul, ha, hb, pow_add]; ring

private def unitsAt (p : ℕ) : Subgroup ℂˣ
    where
  carrier := {z | nu p z ∧ nu p (z⁻¹ : ℂˣ)}
  one_mem' := ⟨nuOne _, nuOne _⟩
  mul_mem' := fun a b => ⟨nuMul a.1 b.1, by rw [mul_inv]; exact nuMul a.2 b.2⟩
  inv_mem' := fun a => ⟨a.2, by simpa using a.1⟩

private def conjU :=
  Units.map (starRingEnd ℂ).toMonoidHom

private lemma conjj : conjU j = j⁻¹ := by
  apply Units.ext
  change conj Complex.I = Complex.I⁻¹; simp

private lemma jp : j ^ 4 = 1 := by
  apply Units.ext; change Complex.I ^ 4 = 1
  norm_num [pow_succ]

private lemma jord : orderOf j = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime jp; intro q hq h
  have : q = 2 := by
    have d := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h)
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d
  subst q; change j ^ 2 ≠ 1; intro e; have h := congrArg Units.val e
  change Complex.I ^ 2 = (1 : ℂ) at h; norm_num at h

private lemma jperiod (a : ℤ) : j ^ a = 1 ↔ 4 ∣ a := by
  rw [← orderOf_dvd_iff_zpow_eq_one, jord]; rfl

private lemma gu (a : Gˣ) : ∃ r : ℤ, (a.val : ℂ) = ↑(j ^ r) := by
  rcases (gaussianInt_isUnit_iff a.val).mp a.isUnit with h | h | h | h
  · use 0; rw [h]; simp
  · use 2; rw [h]; change ((-1 : G) : ℂ) = Complex.I ^ (2 : ℤ); simp [toComplex_def]
  · use 1; rw [h]; simp [j, toComplex_def]
  · use 3; rw [h]; simp [j, toComplex_def, pow_succ]

private lemma clearUnit {p : ℕ} [Fact p.Prime] {z : ℂˣ} (hz : z ∈ unitsAt p) :
    ∃ n N : ℕ, ∃ a : G, ↑z * (p : ℂ) ^ n = (a : ℂ) ∧ a ∣ (p : G) ^ N := by
  obtain ⟨⟨n, a, ha⟩, ⟨m, b, hb⟩⟩ := hz
  refine ⟨n, n + m, a, ha.symm, b, ?_⟩; apply toComplex_injective
  simp only [map_pow, map_natCast, map_mul]
  rw [ha, hb, pow_add]; rw [mul_mul_mul_comm, Units.mul_inv, one_mul]

private lemma associatedCast {a b : G} (h : Associated a b) :
    ∃ i : ℤ, (a : ℂ) = ↑(j ^ i) * (b : ℂ) := by
  obtain ⟨u, e⟩ := h.symm
  obtain ⟨i, hi⟩ := gu u; use i; rw [← e, toComplex_mul, hi, mul_comm]

private lemma primeUnit {p : ℕ} [Fact p.Prime] (a : G) (h : a ≠ 0) (d : a ∣ (p : G)) :
    ofG a h ∈ unitsAt p := by
  obtain ⟨b, hb⟩ := d; constructor
  · use 0, a; simp [ofG]
  · use 1, b; change (b : ℂ) = (a : ℂ)⁻¹ * (p : ℂ) ^ 1
    have e := congrArg toComplex hb; rw [map_natCast, map_mul] at e
    rw [pow_one, e, ← mul_assoc,
      inv_mul_cancel₀ ((map_ne_zero_iff _ toComplex_injective).mpr h), one_mul]

private lemma jmem (p : ℕ) : j ∈ unitsAt p := by
  constructor
  · use 0, (⟨0, 1⟩ : G); simp [j, toComplex_def]
  · use 0, (⟨0, -1⟩ : G); simp [j, toComplex_def]

private abbrev A :=
  ℤ × ℤ × ℤ

private def word (q r : ℂˣ) (a : A) : ℂˣ :=
  j ^ a.1 * q ^ a.2.1 * r ^ a.2.2

private lemma wAdd (q r : ℂˣ) (a b : A) : word q r (a + b) = word q r a * word q r b := by
  simp [word, zpow_add]; ac_rfl

private lemma wNeg (q r : ℂˣ) (a : A) : word q r (-a) = (word q r a)⁻¹ := by
  simp [word, zpow_neg]; ac_rfl

private lemma wSub (q r : ℂˣ) (a b : A) : word q r (a - b) = word q r a / word q r b := by
  rw [sub_eq_add_neg, wAdd, wNeg, div_eq_mul_inv]

private lemma combine (a b c : ℂˣ) (l i k n m o : ℤ) :
    a ^ (l - n) * b ^ (i - m) * c ^ (k - o) * (a ^ n * b ^ m * c ^ o) =
      a ^ l * b ^ i * c ^ k := by
  calc
    _ = (a ^ (l - n) * a ^ n) * (b ^ (i - m) * b ^ m) * (c ^ (k - o) * c ^ o) := by ac_rfl
    _ = _ := by simp only [← zpow_add, sub_add_cancel]

private lemma oneWord (p : ℕ) [Fact p.Prime] (d : G) (hd : Prime d) (k : ℕ)
    (h : Associated (p : G) (d ^ k)) (y : ℂˣ) (hy : y ∈ unitsAt p) :
    ∃ a : A, word (ofG d hd.ne_zero) 1 a = y := by
  let q := ofG d hd.ne_zero
  obtain ⟨n, N, a, ha, da⟩ := clearUnit hy
  have dv : a ∣ d ^ (k * N) := by rw [pow_mul]; exact da.trans (h.pow_pow (n := N)).dvd
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hd (k * N)).mp dv
  obtain ⟨l, hl⟩ := associatedCast hi; obtain ⟨s, hs⟩ := associatedCast h
  have ep : (p : ℂ) = ↑(j ^ s) * (d : ℂ) ^ k := by simpa [map_pow, map_natCast] using hs
  have eq : y * (j ^ s * q ^ (k : ℤ)) ^ n = j ^ l * q ^ (i : ℤ) := by
    apply Units.ext; change ↑y * (↑(j ^ s) * (d : ℂ) ^ k) ^ n = ↑(j ^ l) * (d : ℂ) ^ i
    rw [← ep, ha]; simpa using hl
  refine ⟨(l - s * n, (i : ℤ) - k * n, 0), ?_⟩
  apply mul_right_cancel (b := (j ^ s * q ^ (k : ℤ)) ^ n); rw [eq]
  have H := combine j q 1 l i 0 (s * n) (k * n) 0
  simpa only [word, Prod.fst, Prod.snd, mul_pow, one_zpow, mul_one, zpow_mul, zpow_natCast,
    q] using H

private lemma twoWord (p : ℕ) [Fact p.Prime] (d e : G) (hd : Prime d) (he : Prime e)
    (h : (p : G) = d * e) (y : ℂˣ) (hy : y ∈ unitsAt p) :
    ∃ a : A, word (ofG d hd.ne_zero) (ofG e he.ne_zero) a = y := by
  obtain ⟨n, N, a, ha, da⟩ := clearUnit hy
  rw [h, mul_pow] at da; obtain ⟨b, c, db, dc, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul da
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hd _).mp db
  obtain ⟨j', _, hj⟩ := (dvd_prime_pow he _).mp dc
  obtain ⟨l, hl⟩ := associatedCast hi; obtain ⟨s, hs⟩ := associatedCast hj
  have ep : (p : ℂ) = (d : ℂ) * (e : ℂ) := by simpa using congrArg toComplex h
  have eq :
    y * ((ofG d hd.ne_zero) * (ofG e he.ne_zero)) ^ n =
      j ^ (l + s) * (ofG d hd.ne_zero) ^ i * (ofG e he.ne_zero) ^ j' := by
    apply Units.ext; rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mul]
    change ↑y * ((d : ℂ) * (e : ℂ)) ^ n = _; rw [← ep, ha, toComplex_mul, hl, hs]
    simp [ofG, zpow_add]; ring
  refine ⟨(l + s, (i : ℤ) - n, (j' : ℤ) - n), ?_⟩
  apply mul_right_cancel (b := ((ofG d hd.ne_zero) * (ofG e he.ne_zero)) ^ n); rw [eq]
  simpa only [word, Prod.fst, Prod.snd, mul_pow, sub_zero, zpow_zero, one_mul,
    zpow_natCast] using combine j (ofG d hd.ne_zero) (ofG e he.ne_zero) (l + s) i j' 0 n n

private def gi : Gˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩

private lemma giCast (l : ℤ) : toComplex ((gi ^ l : Gˣ) : G) = ↑(j ^ l) := by
  have h : Units.map toComplex.toMonoidHom gi = j := by
    apply Units.ext
    simp [gi, j, toComplex_def]
  exact
    congrArg Units.val
      ((map_zpow (Units.map toComplex.toMonoidHom) gi l).trans (congrArg (· ^ l) h))

private lemma vanishes {d e : G} (hd : Prime d) (he : e ≠ 0) (nd : ¬d ∣ e) (v : A)
    (hv : word (ofG d hd.ne_zero) (ofG e he) v = 1) : v.2.1 = 0 := by
  obtain ⟨i, n, m⟩ := v; change n = 0
  let a := (gi ^ i : Gˣ); let q := ofG d hd.ne_zero; let r := ofG e he
  change j ^ i * q ^ n * r ^ m = 1 at hv
  have dif (k : ℤ) : (k.toNat : ℤ) - (-k).toNat = k := by omega
  have eq : ((a : G) * d ^ n.toNat * e ^ m.toNat) = d ^ (-n).toNat * e ^ (-m).toNat := by
    apply toComplex_injective; simp only [map_mul, map_pow]; rw [giCast]
    suffices result : j ^ i * q ^ n.toNat * r ^ m.toNat = q ^ (-n).toNat * r ^ (-m).toNat by
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, q, r, ofG, Units.val_mk0] using
        congrArg Units.val result
    have equiv :
      (j ^ i * q ^ n * r ^ m) * (q ^ (-n).toNat * r ^ (-m).toNat) =
        j ^ i * q ^ n.toNat * r ^ m.toNat := by
      have hq : q ^ n * q ^ (-n).toNat = q ^ n.toNat := by
        rw [← zpow_natCast, ← zpow_add, show n + ↑(-n).toNat = (n.toNat : ℤ) by omega,
          zpow_natCast]
      have hr : r ^ m * r ^ (-m).toNat = r ^ m.toNat := by
        rw [← zpow_natCast, ← zpow_add, show m + ↑(-m).toNat = (m.toNat : ℤ) by omega,
          zpow_natCast]
      rw [← hq, ← hr]; ac_rfl
    rw [← equiv, hv, one_mul]
  have M := congrArg (emultiplicity d) eq
  simp only [emultiplicity_mul hd, emultiplicity_pow_self_of_prime hd, emultiplicity_pow hd,
    emultiplicity_of_unit_right hd.not_isUnit a, emultiplicity_eq_zero.mpr nd, mul_zero,
    add_zero, zero_add] at M
  have nn : n.toNat = (-n).toNat := by exact_mod_cast M
  omega

private lemma ofGone : ofG 1 one_ne_zero = 1 := by apply Units.ext; simp [ofG]

private lemma oneKer (d : G) (hd : Prime d) (v : A) :
    word (ofG d hd.ne_zero) 1 v = 1 ↔ 4 ∣ v.1 ∧ v.2.1 = 0 := by
  constructor
  · intro h
    have n := vanishes hd one_ne_zero hd.not_dvd_one v (by simpa only [ofGone] using h)
    refine ⟨?_, n⟩; rw [← jperiod]; simpa only [word, n, zpow_zero, one_zpow, mul_one] using h
  · rintro ⟨k, n⟩; simp [word, n, jperiod _ |>.mpr k]

private lemma twoKer (d e : G) (hd : Prime d) (he : Prime e) (ne : ¬Associated d e) (v : A) :
    word (ofG d hd.ne_zero) (ofG e he.ne_zero) v = 1 ↔ 4 ∣ v.1 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
  constructor
  · intro h; have n := vanishes hd he.ne_zero (mt (hd.dvd_prime_iff_associated he).mp ne) v h
    have m :=
      vanishes he hd.ne_zero (mt (he.dvd_prime_iff_associated hd).mp (fun a => ne a.symm))
        (v.1, v.2.2, v.2.1) (by simpa [word, mul_right_comm] using h)
    refine ⟨?_, n, m⟩; rw [← jperiod]; change v.2.2 = 0 at m
    simpa only [word, n, m, zpow_zero, mul_one] using h
  · rintro ⟨k, n, m⟩; simp [word, n, m, jperiod _ |>.mpr k]

private inductive Kind
  | ram
  | split
  | inert
  deriving DecidableEq

private def sigma : Kind → A → A
  | .ram, (i, n, _) => (-i - n, n, 0)
  | .split, (i, n, m) => (-i, m, n)
  | .inert, (i, n, _) => (-i, n, 0)

private def zeroW (k : Kind) (v : A) :=
  4 ∣ v.1 ∧ v.2.1 = 0 ∧ (k = .split → v.2.2 = 0)

private abbrev Pi :=
  ℤ × ℤ

private def gen (k : Kind) (minus : Bool) (b : Pi) : A :=
  if minus then (b.1, 0, 0) else (2 * b.1, if k = .inert then b.2 else 0, 0)

private def edge (k : Kind) (minus : Bool) (v : A) : A :=
  if minus then sigma k v - v else sigma k v + v

private def d₁ (k : Kind) (minus : Bool) : ℕ :=
  if minus && k = .ram then 1 else 2

private def d₂ (k : Kind) (minus : Bool) : ℕ :=
  if !minus && k = .inert then 2 else 1

private lemma genadd (k : Kind) (b : Bool) (x y : Pi) :
    gen k b (x + y) = gen k b x + gen k b y := by cases k <;> cases b <;> simp [gen, mul_add]

private lemma closed (k : Kind) (b : Bool) (x : Pi) : zeroW k (edge k (!b) (gen k b x)) := by
  cases k <;> cases b <;> simp [gen, edge, sigma, zeroW] <;> omega

private lemma cover (k : Kind) (b : Bool) (v : A) (h : zeroW k (edge k (!b) v)) :
    ∃ z : Pi, ∃ w : A, zeroW k (v - (gen k b z + edge k b w)) := by
  obtain ⟨i, n, m⟩ := v; cases k <;> cases b
  · use ((i + n / 2) / 2, 0), (0, n / 2, 0); simp [gen, edge, sigma, zeroW] at *; omega
  · use (i, 0), (0, 0, 0); simp [gen, edge, sigma, zeroW] at *; omega
  · use (i / 2, 0), (0, n, 0); simp [gen, edge, sigma, zeroW] at *; omega
  · use (i, 0), (0, 0, n); simp [gen, edge, sigma, zeroW] at *; omega
  · use (i / 2, n), (0, 0, 0); simp [gen, edge, sigma, zeroW] at *; omega
  · use (i, 0), (0, 0, 0); simp [gen, edge, sigma, zeroW] at *; omega

private lemma kernelIndex (k : Kind) (b : Bool) (z : Pi) :
    (∃ w : A, zeroW k (gen k b z - edge k b w)) ↔ ↑(d₁ k b) ∣ z.1 ∧ (d₂ k b : ℤ) ∣ z.2 := by
  obtain ⟨i, l⟩ := z; constructor
  · rintro ⟨⟨a, n, m⟩, h⟩
    cases k <;> cases b <;> simp [gen, edge, sigma, zeroW, d₁, d₂] at * <;> omega
  · intro h; cases k <;> cases b
    · use (0, 0, 0); simp [gen, edge, sigma, zeroW, d₁, d₂] at *; omega
    · use (0, -i, 0); simp [gen, edge, sigma, zeroW, d₁, d₂] at *
    · use (0, 0, 0); simp [gen, edge, sigma, zeroW, d₁, d₂] at *; omega
    · use (-(i / 2), 0, 0); simp [gen, edge, sigma, zeroW, d₁, d₂] at *; omega
    · use (0, l / 2, 0); simp [gen, edge, sigma, zeroW, d₁, d₂] at *; omega
    · use (-(i / 2), 0, 0); simp [gen, edge, sigma, zeroW, d₁, d₂] at *; omega

private def act (b : Bool) : ℂˣ →* ℂˣ :=
  if b then conjU / MonoidHom.id ℂˣ else conjU * MonoidHom.id ℂˣ

private lemma actWord (b : Bool) (k : Kind) (q r : ℂˣ)
    (hs : ∀ a, conjU (word q r a) = word q r (sigma k a)) (v : A) :
    act b (word q r v) = word q r (edge k b v) := by
  cases b <;> simp [act, edge, wAdd, wSub, hs]

private def castIndex (k : Kind) (b : Bool) : Pi →+ ZMod (d₁ k b) × ZMod (d₂ k b) :=
  ((Int.castAddHom _).comp (AddMonoidHom.fst ..)).prod
    ((Int.castAddHom _).comp (AddMonoidHom.snd ..))

private lemma castSur (k : Kind) (b : Bool) : Function.Surjective (castIndex k b) := by
  rintro ⟨x, y⟩; obtain ⟨i, hi⟩ := ZMod.intCast_surjective x
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective y
  exact ⟨(i, j), Prod.ext hi hj⟩

private abbrev cycles (p : ℕ) (b : Bool) :=
  unitsAt p ⊓ (act (!b)).ker

private abbrev bound (p : ℕ) (b : Bool) :=
  ((unitsAt p).map (act b)).subgroupOf (cycles p b)

private lemma sameKernel {G H L : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup L]
    (f : G →+ H) (g : G →+ L) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : f.ker = g.ker) : ∃ e : H ≃+ L, ∀ x, e (f x) = g x := by
  let F := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let T := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  let J := QuotientAddGroup.quotientAddEquivOfEq he
  refine ⟨F.symm.trans (J.trans T), ?_⟩; intro x
  have h : F (QuotientAddGroup.mk x) = f x := rfl
  change T (J (F.symm (f x))) = g x; rw [← h, F.symm_apply_apply]
  rw [show J (QuotientAddGroup.mk x) = QuotientAddGroup.mk x from
      QuotientAddGroup.quotientAddEquivOfEq_mk he x]
  rfl

set_option maxHeartbeats 800000 in
-- The quotient and its additive type synonym have several nested subgroup instances.
-- The quotient and its additive type synonym have several nested subgroup instances.

private lemma classify (p : ℕ) (k : Kind) (q r : ℂˣ) (mem : ∀ v, word q r v ∈ unitsAt p)
    (sur : ∀ y ∈ unitsAt p, ∃ v, word q r v = y) (ker : ∀ v, word q r v = 1 ↔ zeroW k v)
    (hs : ∀ v, conjU (word q r v) = word q r (sigma k v)) (b : Bool) :
    let Q := (cycles p b) ⧸ bound p b
    ∃ e : Additive Q ≃+ (ZMod (d₁ k b) × ZMod (d₂ k b)),
      ∀ x : Pi,
        ∃ u : cycles p b,
          u.val = word q r (gen k b x) ∧
            e (Additive.ofMul (QuotientGroup.mk u)) = castIndex k b x := by
  intro Q
  let rep (z : Pi) : cycles p b :=
    ⟨word q r (gen k b z), mem _, by
      change act (!b) _ = 1; rw [actWord _ _ _ _ hs, ker]
      exact closed ..⟩
  let f : Pi →+ Additive Q :=
    { toFun := fun z => Additive.ofMul (QuotientGroup.mk (rep z))
      map_zero' := by
        apply congrArg Additive.ofMul
        have er : rep 0 = 1 := Subtype.ext (by cases k <;> cases b <;> simp [rep, gen, word])
        rw [er]; rfl
      map_add' := fun x y =>
        congrArg Additive.ofMul
          ((congrArg (QuotientGroup.mk' (bound p b))
                (Subtype.ext
                    (by change word q r (gen k b (x + y)) = _; rw [genadd, wAdd]; rfl) :
                  rep (x + y) = rep x * rep y)).trans
            (map_mul _ _ _)) }
  have eqs (u v : cycles p b) :
    (QuotientGroup.mk u : Q) = QuotientGroup.mk v ↔
      ∃ w : A, u.val / v.val = word q r (edge k b w) := by
    rw [QuotientGroup.eq_iff_div_mem]; change (∃ y ∈ unitsAt p, act b y = u.val / v.val) ↔ _
    constructor
    · rintro ⟨y, hy, e⟩; obtain ⟨w, rfl⟩ := sur y hy
      exact ⟨w, e.symm.trans (actWord _ k q r hs _)⟩
    · rintro ⟨w, e⟩; exact ⟨_, mem w, (actWord _ k q r hs _).trans e.symm⟩
  have onto : Function.Surjective f := by
    intro x; obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (bound p b) (Additive.toMul x)
    obtain ⟨v, hv⟩ := sur u.val u.property.1
    have hc := u.property.2; change act (!b) u.val = 1 at hc
    rw [← hv, actWord _ k q r hs _, ker] at hc
    obtain ⟨z, w, hw⟩ := cover k b v hc
    refine ⟨z, ?_⟩; change QuotientGroup.mk (rep z) = Additive.toMul x; rw [← hu]; symm
    apply (eqs u (rep z)).mpr; use w
    have H := (ker _).mpr hw; rw [wSub, wAdd, div_eq_one] at H
    change _ / word q r (gen k b z) = _; rw [← hv, H]; simp
  have equiv : f.ker = (castIndex k b).ker := by
    ext z; change f z = 0 ↔ _
    change (QuotientGroup.mk (rep z) : Q) = QuotientGroup.mk (1 : cycles p b) ↔ _
    rw [eqs]; simp only [OneMemClass.coe_one, div_one]
    change (∃ w : A, word q r (gen k b z) = word q r (edge k b w)) ↔ _
    have iffW (u v : A) : word q r u = word q r v ↔ zeroW k (u - v) := by
      rw [← ker, wSub, div_eq_one]
    simp_rw [iffW]; rw [kernelIndex]
    change _ ↔ ((z.1 : ZMod (d₁ k b)), (z.2 : ZMod (d₂ k b))) = 0
    rw [Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  obtain ⟨e, he⟩ :=
    sameKernel (G := Pi) (H := Additive Q) (L := ZMod (d₁ k b) × ZMod (d₂ k b)) f
      (castIndex k b) onto (castSur k b) equiv
  exact ⟨e, fun x => ⟨rep x, rfl, he x⟩⟩

private def kind (p : ℕ) :=
  if p = 2 then Kind.ram else if p % 4 = 1 then .split else .inert

private lemma conjugateOfG (a : G) (h : a ≠ 0) : (conjU (ofG a h) : ℂˣ).val = (star a : G) :=
  by change conj (a : ℂ) = ((star a : G) : ℂ); exact (toComplex_star a).symm

private lemma wordMem {p : ℕ} (q r : ℂˣ) (hq : q ∈ unitsAt p) (hr : r ∈ unitsAt p) (v : A) :
    word q r v ∈ unitsAt p :=
  (unitsAt p).mul_mem
    ((unitsAt p).mul_mem ((unitsAt p).zpow_mem (jmem _) _) ((unitsAt p).zpow_mem hq _))
    ((unitsAt p).zpow_mem hr _)

private lemma generators (p : ℕ) [Fact p.Prime] :
    ∃ q r : ℂˣ,
      (∀ v, word q r v ∈ unitsAt p) ∧
        (∀ y ∈ unitsAt p, ∃ v, word q r v = y) ∧
          (∀ v, word q r v = 1 ↔ zeroW (kind p) v) ∧
            (∀ v, conjU (word q r v) = word q r (sigma (kind p) v)) ∧
              (kind p = .inert → q = pin p) := by
  have hp := (Fact.out : p.Prime)
  by_cases ep : p = 2
  · subst p; have k : kind 2 = .ram := rfl
    let d : G := ⟨1, 1⟩; have pr : Prime d := gaussianInt_prime_one_add_I
    have ass : Associated (2 : G) (d ^ 2) := by
      rw [gaussianInt_two_eq]
      apply associated_unit_mul_left _ _ (Units.isUnit _)
    let q := ofG d pr.ne_zero
    have mem :=
      primeUnit (p := 2) d pr.ne_zero
        (dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) ass.symm.dvd)
    have cj : conjU q = j⁻¹ * q := by
      apply Units.ext; rw [conjugateOfG]
      change ((star d : G) : ℂ) = Complex.I⁻¹ * (d : ℂ); simp [d, toComplex_def]; ring_nf
      norm_num; ring
    refine ⟨q, 1, wordMem _ _ mem (one_mem _), oneWord 2 d pr 2 ass, ?_, ?_, by simp [k]⟩
    · intro v; simpa [k, zeroW] using oneKer d pr v
    · rintro ⟨i, n, m⟩
      simp [k, word, sigma, conjj, cj, map_zpow, mul_zpow, zpow_sub, zpow_neg]; group
  · by_cases sp : p % 4 = 1
    · have k : kind p = .split := by simp [kind, ep, sp]
      obtain ⟨d, hn, hd⟩ := gaussianInt_split_prime sp
      obtain ⟨heq, he⟩ := gaussianInt_split_conj hn
      let q := ofG d hd.ne_zero; let r := ofG (star d) he.ne_zero
      have hq : q ∈ unitsAt p := primeUnit _ _ (heq ▸ dvd_mul_right ..)
      have hr : r ∈ unitsAt p := primeUnit _ _ (heq ▸ dvd_mul_left ..)
      have cj : conjU q = r := Units.ext (conjugateOfG _ _)
      have cjr : conjU r = q := Units.ext (by rw [conjugateOfG, star_star]; rfl)
      refine ⟨q, r, wordMem _ _ hq hr, twoWord p d (star d) hd he heq, ?_, ?_, by simp [k]⟩
      · intro v
        simpa [k, zeroW] using
          twoKer d (star d) hd he (fun e => gaussianInt_split_nonassociated hn sp e.symm) v
      · rintro ⟨i, n, m⟩; simp [k, word, sigma, conjj, cj, cjr, map_zpow, zpow_neg]; ac_rfl
    · have mod3 : p % 4 = 3 := by have := hp.eq_two_or_odd.resolve_left ep; omega
      have k : kind p = .inert := by simp [kind, ep, sp]
      have hd := (prime_iff_mod_four_eq_three_of_nat_prime p).mpr mod3
      have cj : conjU (pin p) = pin p :=
        Units.ext (by change (conjU (ofG _ _)).val = _; rw [conjugateOfG]; simp [pin, ofG])
      refine
        ⟨pin p, 1, wordMem _ _ (primeUnit _ _ dvd_rfl) (one_mem _),
          oneWord p _ hd 1 (by simp), ?_, ?_, fun _ => rfl⟩
      · intro v; simpa [k, zeroW, pin] using oneKer _ hd v
      · rintro ⟨i, n, m⟩; simp [k, word, sigma, conjj, cj, map_zpow, zpow_neg]

/-- **Both Tate norm quotients of Gaussian S-units at one rational prime.**
Let $p$ be a prime and $U=\mathbb Z[i,1/p]^\times$, with $\mathrm{Gal}(\mathbb Q(i)/\mathbb Q)$
acting by conjugation. The fixed units modulo norms and norm-one units modulo coboundaries have
types (C₂,1) at 2, (C₂,C₂) at a split prime, and (C₂×C₂,C₂) at an inert prime. Generators are
represented by $-1$, by $p$ in the inert case, and by $i$; here $C_1$ is the trivial group. In the
ramified case i is itself a coboundary.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, VII, Proposition 3.1, pp. 207–209. The Gaussian group calculations and representatives
are derived here; the stated ratio agrees with Milne's permutation-lattice calculation. -/
public theorem gaussian_s_unit_tate_norm_quotients (p : ℕ) [Fact p.Prime] :
    ∃ U : Subgroup ℂˣ,
      (∀ z : ℂˣ,
          z ∈ U ↔
            (∃ n : ℕ, ∃ a : GaussianInt, (a : ℂ) = (z : ℂ) * (p : ℂ) ^ n) ∧
              (∃ n : ℕ, ∃ a : GaussianInt, (a : ℂ) = ((z⁻¹ : ℂˣ) : ℂ) * (p : ℂ) ^ n)) ∧
        let σ := Units.map (starRingEnd ℂ).toMonoidHom
        let α (b : Bool) := if b then σ / MonoidHom.id ℂˣ else σ * MonoidHom.id ℂˣ
        let C (b : Bool) := U ⊓ (α (!b)).ker
        let Q (b : Bool) := C b ⧸ (U.map (α b)).subgroupOf (C b)
        (∀ b : Bool,
            let m := if b && p = 2 then 1 else 2
            let n := if !b && p % 4 = 3 then 2 else 1
            ∃ e : Additive (Q b) ≃+ (ZMod m × ZMod n),
              ∀ i l : ℤ,
                ∃ z : C b,
                  (z.val : ℂ) =
                      (if b then Complex.I ^ i
                      else (-1 : ℂ) ^ i * (if p % 4 = 3 then (p : ℂ) ^ l else 1)) ∧
                    e (Additive.ofMul (QuotientGroup.mk z)) = ((i : ZMod m), (l : ZMod n))) ∧
          (Nat.card (Q false) : ℚ) / Nat.card (Q true) = (if p % 4 = 1 then 1 else 2) := by
  refine ⟨unitsAt p, fun _ => Iff.rfl, ?_⟩; intro σ α C Q
  obtain ⟨q, r, mem, sur, ker, hs, qi⟩ := generators p
  have B (b : Bool) := classify p (kind p) q r mem sur ker hs b
  have ik : kind p = .inert ↔ p % 4 = 3 := by
    have odd := (Fact.out : p.Prime).eq_two_or_odd
    by_cases ht : p = 2 <;> by_cases h : p % 4 = 1 <;> simp_all [kind]; omega
  have rk : kind p = .ram ↔ p = 2 := by
    by_cases e : p = 2 <;> by_cases h : p % 4 = 1 <;> simp [kind, e, h]
  constructor
  · intro b m n
    have mm : d₁ (kind p) b = m := by simp only [d₁, m, decide_eq_decide.mpr rk]
    have nn : d₂ (kind p) b = n := by simp only [d₂, n, decide_eq_decide.mpr ik]
    rw [← mm, ← nn]; obtain ⟨e, he⟩ := B b; use e; intro i l; obtain ⟨z, hz, eg⟩ := he (i, l)
    refine ⟨z, ?_, eg⟩; rw [hz]; cases b
    · by_cases hi : kind p = .inert
      · rw [qi hi]; simp [gen, word, hi, ik.mp hi, zpow_mul, j, pin, ofG]
      · simp [gen, word, hi, mt ik.mpr hi, zpow_mul, j]
    · simp [gen, word, j]
  · have sizes (b : Bool) : Nat.card (Q b) = d₁ (kind p) b * d₂ (kind p) b := by
      obtain ⟨e, _⟩ := B b; change Nat.card (Additive ((cycles p b) ⧸ bound p b)) = _
      rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    rw [sizes, sizes]
    by_cases ep : p = 2 <;> by_cases sp : p % 4 = 1 <;> simp_all [kind, d₁, d₂]; norm_num

end
end GaussianInt
