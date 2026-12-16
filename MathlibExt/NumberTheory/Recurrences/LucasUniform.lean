/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasDiscriminantRank
import MathlibExt.NumberTheory.Recurrences.LucasUniformTwo
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Uniform distribution at discriminant primes

Over the prime field the characteristic polynomial has a single nonzero root $a$.
Separate the indices by their residue modulo the order of $a$. For odd primes, Cassini's
identity lifts collisions within each class to collisions of consecutive pairs. The rank
of appearance then separates the indices in a period. A finite bijection counts the fibres.
-/

namespace MetaMathlibExt.LucasUniform

open Finset

-- Within a period, record both the term and the index class. Injectivity of this map
-- implies surjectivity, so each term has exactly one occurrence in each class.
private theorem count (L : LucasSequenceParams) (N E : ℕ) (hN : 0 < N) (hE : 0 < E)
    (hc : N.Coprime E) (hper : lucasUPeriod L N = N * E)
    (hsep : ∀ m t : ℕ, E ∣ t → (lucasU L m : ZMod N) = lucasU L (m + t) → N ∣ t)
    (r : ZMod N) :
    ((range (lucasUPeriod L N)).filter fun k => (lucasU L k : ZMod N) = r).card = E := by
  let : NeZero N := ⟨hN.ne'⟩
  let f (k : Fin (N * E)) : ZMod N × Fin E := (lucasU L k, ⟨k.val % E, Nat.mod_lt _ hE⟩)
  have eq_of_le (m n : Fin (N * E)) (hle : m.val ≤ n.val) (heq : f m = f n) : m = n := by
    have he : E ∣ n.val - m.val :=
      (Nat.modEq_iff_dvd' hle).mp (congrArg (fun z : ZMod N × Fin E => z.2.val) heq)
    have hn := hsep m (n.val - m.val) he (by
      rw [Nat.add_sub_of_le hle]; exact congrArg Prod.fst heq)
    have hd := hc.mul_dvd_of_dvd_of_dvd hn he
    apply Fin.ext
    by_contra h
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hinj : Function.Injective f := by
    intro m n h
    rcases le_total m.val n.val with hmn | hnm
    · exact eq_of_le m n hmn h
    · exact (eq_of_le n m hnm h.symm).symm
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [Fintype.card_prod, ZMod.card]⟩
  rw [hper]
  refine Eq.trans ?_ (card_fin E)
  refine card_bij (fun k _ => (⟨k % E, Nat.mod_lt _ hE⟩ : Fin E)) (fun _ _ => mem_univ _) ?_ ?_
  · intro k hk l hl hkl
    obtain ⟨hk, hr⟩ := mem_filter.mp hk
    obtain ⟨hl, hs⟩ := mem_filter.mp hl
    exact congrArg Fin.val (hinj (a₁ := ⟨k, mem_range.mp hk⟩) (a₂ := ⟨l, mem_range.mp hl⟩)
      (Prod.ext (hr.trans hs.symm) hkl))
  · intro b _
    obtain ⟨k, hk⟩ := hbij.2 (r, b)
    exact ⟨k, mem_filter.mpr ⟨mem_range.mpr k.isLt, congrArg Prod.fst hk⟩, congrArg Prod.snd hk⟩

variable {L : LucasSequenceParams} {p : ℕ} [Fact p.Prime]

-- The field formula is written without a predecessor, so it also works at index zero.
private structure Root (L : LucasSequenceParams) (p : ℕ) [Fact p.Prime] (a : ZMod p) : Prop where
  ne : a ≠ 0
  sum : a + a = L.p
  prod : a * a = L.q
  term : ∀ k : ℕ, (lucasU L k : ZMod p) * a = k * a ^ k

private theorem root_exists (hp : p.Prime) (hq : ¬ (p : ℤ) ∣ L.q)
    (hD : (p : ℤ) ∣ L.p ^ 2 - 4 * L.q) : ∃ a : ZMod p, Root L p a := by
  have hd : (L.p : ZMod p) ^ 2 = 4 * L.q := by
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, sub_eq_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD
  have hq' : (L.q : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hq
  obtain ⟨a, hs, hm⟩ : ∃ a : ZMod p, a + a = L.p ∧ a * a = L.q := by
    by_cases hp2 : p = 2
    · subst p
      have hz : (L.p : ZMod 2) = 0 := eq_zero_of_pow_eq_zero (by
        rw [hd, show (4 : ZMod 2) = 0 from rfl, zero_mul] : (L.p : ZMod 2) ^ 2 = 0)
      refine ⟨1, by rw [hz]; rfl, ?_⟩
      rw [one_mul]
      simpa using (ZMod.pow_card_sub_one_eq_one hq').symm
    · have h2 : (2 : ZMod p) ≠ 0 := by
        intro he
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast he)))
      refine ⟨L.p / 2, by field_simp; ring, ?_⟩
      field_simp
      linear_combination hd
  refine ⟨a, ?_, hs, hm, fun k => ?_⟩
  · exact fun hz => hq' (by rw [← hm, hz, zero_mul])
  rw [((lucas_binet_formulas_of_field L a a hs hm).2 rfl k).1]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, mul_assoc, ← pow_succ]

private theorem Root.succ {a : ZMod p} (h : Root L p a) (m : ℕ) :
    (lucasU L (m + 1) : ZMod p) = a ^ m + (lucasU L m : ZMod p) * a := by
  apply mul_right_cancel₀ h.ne
  rw [h.term (m + 1), h.term m, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem Root.coprime {a : ZMod p} (h : Root L p a) (hp : p.Prime) :
    p.Coprime (orderOf a) :=
  Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h.ne))
    ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right _))

private theorem Root.order_pos {a : ZMod p} (h : Root L p a) (hp : p.Prime) :
    0 < orderOf a :=
  Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h.ne))
    (Nat.sub_pos_of_lt hp.one_lt)

private theorem Root.restricted {a : ZMod p} (h : Root L p a) (hp : p.Prime)
    (i : ℕ) (hi : 1 ≤ i) :
    lucasURestrictedPeriod L (p ^ i) = lucasRankOfAppearance L (p ^ i) := by
  unfold lucasURestrictedPeriod lucasRankOfAppearance
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hk => ⟨hk.1, hk.2.1⟩, fun hk => ⟨hk.1, hk.2, ?_⟩⟩
  have hd : (p : ℤ) ∣ lucasU L k :=
    dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : i ≠ 0)) hk.2
  have hn : ¬ (p : ℤ) ∣ lucasU L (k + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, h.succ, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd,
      zero_mul, add_zero]
    exact pow_ne_zero _ h.ne
  rw [Nat.cast_pow]
  exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hn).pow_left.symm

private theorem Root.collide {a : ZMod p} (h : Root L p a) (m t : ℕ) (he : orderOf a ∣ t)
    (hu : (lucasU L m : ZMod p) = lucasU L (m + t)) : p ∣ t := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hs := congrArg (· * a) hu
  rw [h.term, h.term, pow_add, orderOf_dvd_iff_pow_eq_one.mp he, mul_one, Nat.cast_add] at hs
  exact (add_eq_left.mp (mul_right_cancel₀ (pow_ne_zero m h.ne) hs.symm))

private theorem Root.period {a : ZMod p} (h : Root L p a) (hp : p.Prime) :
    lucasUPeriod L p = p * orderOf a := by
  have crit (t : ℕ) : lucasUPeriod L p ∣ t ↔ p ∣ t ∧ orderOf a ∣ t := by
    rw [lucasUPeriod_dvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero, h.succ,
      orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff]
    have hz : (lucasU L t : ZMod p) = 0 ↔ (t : ZMod p) = 0 := by
      rw [← mul_eq_zero_iff_right h.ne, h.term, mul_eq_zero_iff_right (pow_ne_zero t h.ne)]
    rw [← hz]
    exact and_congr_right fun he => by rw [he, zero_mul, add_zero]
  exact Nat.dvd_antisymm ((crit _).mpr ⟨dvd_mul_right .., dvd_mul_left ..⟩)
    (by
      obtain ⟨h₁, h₂⟩ := (crit _).mp (dvd_refl _)
      exact (h.coprime hp).mul_dvd_of_dvd_of_dvd h₁ h₂)

-- Raising a unit congruent to 1 to a p-th power gains a digit of precision.
omit [Fact p.Prime] in
private theorem pow_lift (hp : p.Prime) (x : ℤ) (hx : x ≡ 1 [ZMOD p]) (i : ℕ) :
    x ^ (p ^ i) ≡ 1 [ZMOD (p : ℤ) ^ (i + 1)] := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    let y := x ^ (p ^ i) - 1
    have hy : (p : ℤ) ^ (i + 1) ∣ y := ih.symm.dvd
    obtain ⟨r, hr⟩ := (Commute.one_right y).exists_add_pow_prime_eq hp
    have hy2 : (p : ℤ) ^ (i + 2) ∣ y ^ p := by
      apply dvd_trans _ (pow_dvd_pow y hp.two_le)
      exact (pow_dvd_pow _ (show i + 2 ≤ i + 1 + (i + 1) by omega)).trans
        (by rw [pow_add, sq]; exact mul_dvd_mul hy hy)
    have hp' : (p : ℤ) ^ (i + 2) ∣ p * y * r := by
      rw [pow_succ']
      exact (mul_dvd_mul (dvd_refl _) hy).mul_right _
    rw [pow_succ p i, pow_mul, show x ^ (p ^ i) = y + 1 by unfold y; ring, hr, one_pow,
      mul_one, add_right_comm (y ^ p)]
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr (dvd_add hy2 hp')).add_right 1

private theorem Root.det_shift {a : ZMod p} (h : Root L p a) (hp : p.Prime)
    (j t m : ℕ) (ht : p ^ j ∣ t) (he : orderOf a ∣ t) :
    L.q ^ (m + t) ≡ L.q ^ m [ZMOD (p : ℤ) ^ (j + 1)] := by
  have hq : L.q ^ orderOf a ≡ 1 [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ← h.prod, mul_pow, pow_orderOf_eq_one,
      one_mul, Int.cast_one]
  obtain ⟨k, hk⟩ := ((h.coprime hp).pow_left j).symm.mul_dvd_of_dvd_of_dvd he ht
  rw [hk, pow_add L.q m, pow_mul L.q, pow_mul L.q]
  simpa only [one_pow, mul_one] using ((pow_lift hp _ hq j).pow k).mul_left (L.q ^ m)

-- On a fixed index class modulo the root order, equal terms force equal successors.
-- The second factor in the difference of the Cassini quadratics reduces to 2a^m.
private theorem Root.next {a : ZMod p} (h : Root L p a) (hp : p.Prime) (h2 : p ≠ 2)
    (j t m : ℕ) (ht : p ^ j ∣ t) (he : orderOf a ∣ t)
    (hu : lucasU L m ≡ lucasU L (m + t) [ZMOD (p : ℤ) ^ (j + 1)]) :
    lucasU L (m + 1) ≡ lucasU L (m + t + 1) [ZMOD (p : ℤ) ^ (j + 1)] := by
  let A := lucasU L (m + 1)
  let B := lucasU L (m + t + 1)
  let u := lucasU L m
  let M := (p : ℤ) ^ (j + 1)
  have hunit : IsCoprime M (B + A - L.p * u) := by
    apply IsCoprime.pow_left
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    have heq := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (hu.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _)))
    have h2' : (2 : ZMod p) ≠ 0 := by
      intro hz
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : ((B + A - L.p * u : ℤ) : ZMod p) = 2 * a ^ m := by
      unfold A B u
      push_cast
      rw [h.succ, h.succ, ← heq, pow_add, orderOf_dvd_iff_pow_eq_one.mp he, ← h.sum]
      ring
    rw [hcast]
    exact mul_ne_zero h2' (pow_ne_zero _ h.ne)
  have cassini (k : ℕ) : lucasU L (k + 1) ^ 2 - lucasU L k *
      (L.p * lucasU L (k + 1) - L.q * lucasU L k) = L.q ^ k := by
    rw [← lucasU_add_two, lucasU_cassini]
  have hquad : A ^ 2 - u * (L.p * A - L.q * u) ≡
      B ^ 2 - u * (L.p * B - L.q * u) [ZMOD M] := by
    refine Int.ModEq.trans ?_ (Int.ModEq.refl (B ^ 2) |>.sub
      (hu.symm.mul ((Int.ModEq.refl (L.p * B)).sub (hu.symm.mul_left L.q))))
    unfold A u B
    rw [cassini, cassini]
    exact (h.det_shift hp j t m ht he).symm
  apply Int.modEq_iff_dvd.mpr
  apply hunit.dvd_of_dvd_mul_right
  change M ∣ (B - A) * (B + A - L.p * u)
  convert hquad.dvd using 1
  ring

-- Work backwards through the recurrence, cancelling Q at each step.
omit [Fact p.Prime] in
private theorem back {i : ℕ} (hc : IsCoprime ((p : ℤ) ^ i) L.q) (t m : ℕ)
    (h₀ : lucasU L m ≡ lucasU L (m + t) [ZMOD (p : ℤ) ^ i])
    (h₁ : lucasU L (m + 1) ≡ lucasU L (m + t + 1) [ZMOD (p : ℤ) ^ i]) :
    (p : ℤ) ^ i ∣ lucasU L t := by
  induction m with
  | zero => simpa only [Nat.zero_add, lucasU_zero, sub_zero] using h₀.dvd
  | succ m ih =>
    rw [Nat.succ_add m t] at h₀ h₁
    apply ih _ h₀
    change lucasU L (m + 2) ≡ lucasU L (m + t + 2) [ZMOD (p : ℤ) ^ i] at h₁
    rw [lucasU_add_two, lucasU_add_two] at h₁
    have hd := ((h₀.mul_left L.p).sub h₁).dvd
    rw [sub_sub_cancel, sub_sub_cancel, ← mul_sub] at hd
    exact Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_left hd)

private theorem Root.uniform_odd {a : ZMod p} (h : Root L p a) (hp : p.Prime) (h2 : p ≠ 2)
    (hq : ¬ (p : ℤ) ∣ L.q) (hrank : ∀ i, 1 ≤ i → lucasRankOfAppearance L (p ^ i) = p ^ i)
    (i : ℕ) (hi : 1 ≤ i) :
    lucasUPeriod L (p ^ i) = p ^ i * orderOf a ∧
      ∀ r : ZMod (p ^ i), ((range (lucasUPeriod L (p ^ i))).filter
        fun k => (lucasU L k : ZMod (p ^ i)) = r).card = orderOf a := by
  have hc := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hq
  have zero (j t : ℕ) (hj : 1 ≤ j) : (p : ℤ) ^ j ∣ lucasU L t ↔ p ^ j ∣ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [lucasU_zero]
    rw [← Nat.cast_pow, (lucasRankOfAppearance_properties L).1 _ t (pow_pos hp.pos _) ht
      (by rw [Nat.cast_pow]; exact Int.isCoprime_iff_gcd_eq_one.mp hc.pow_left), hrank j hj]
  have sep (m t : ℕ) (he : orderOf a ∣ t) (j : ℕ)
      (hu : lucasU L m ≡ lucasU L (m + t) [ZMOD (p : ℤ) ^ j]) : p ^ j ∣ t := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht := ih (hu.of_dvd (pow_dvd_pow _ (Nat.le_succ j)))
      exact (zero _ t (Nat.succ_pos j)).mp
        (back hc.pow_left t m hu (h.next hp h2 j t m ht he hu))
  have hper : lucasUPeriod L (p ^ i) = p ^ i * orderOf a := by
    apply Nat.dvd_antisymm
    · rw [lucasUPeriod_dvd_iff, Nat.cast_pow]
      have hu := (zero i _ hi).mpr (dvd_mul_right (p ^ i) (orderOf a))
      refine ⟨hu, ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hx := h.next hp h2 j (p ^ (j + 1) * orderOf a) 0
        ((pow_dvd_pow _ (Nat.le_succ _)).trans (dvd_mul_right ..)) (dvd_mul_left ..)
        (by rw [zero_add, lucasU_zero]; exact (Int.modEq_zero_iff_dvd.mpr hu).symm)
      simpa only [zero_add, lucasU_one] using hx.dvd
    · obtain ⟨h₀, h₁⟩ := (lucasUPeriod_dvd_iff L (p ^ i) _).mp (dvd_refl _)
      rw [Nat.cast_pow] at h₀ h₁
      have hd := dvd_pow_self (p : ℤ) (by omega : i ≠ 0)
      have hsmall := (lucasUPeriod_dvd_iff L p _).mpr ⟨hd.trans h₀, hd.trans h₁⟩
      rw [h.period hp] at hsmall
      exact ((h.coprime hp).pow_left i).mul_dvd_of_dvd_of_dvd ((zero i _ hi).mp h₀)
        ((dvd_mul_left ..).trans hsmall)
  refine ⟨hper, count L _ _ (pow_pos hp.pos i) (h.order_pos hp) ((h.coprime hp).pow_left i)
    hper (fun m t he hu => sep m t he i ?_)⟩
  rwa [ZMod.intCast_eq_intCast_iff, Nat.cast_pow] at hu

omit [Fact p.Prime] in
private theorem two_uniform (L : LucasSequenceParams) (hnd : IsNondegenerateLucasPair L.p L.q)
    (hP : L.p ≡ 2 [ZMOD 4]) (hQ : -L.q ≡ -1 [ZMOD 4]) (i : ℕ) (hi : 1 ≤ i)
    (r : ZMod (2 ^ i)) :
    ((range (lucasUPeriod L (2 ^ i))).filter fun k => (lucasU L k : ZMod (2 ^ i)) = r).card =
      1 := by
  have he : Even L.p := by rw [Int.ModEq] at hP; exact even_iff_two_dvd.mpr (by omega)
  have ho : Odd L.q := by rw [Int.ModEq] at hQ; exact Int.odd_iff.mpr (by omega)
  have hper : lucasUPeriod L (2 ^ i) = 2 ^ i * 1 := by
    rw [mul_one]
    apply Nat.dvd_antisymm
    · exact ((lucasU_sum_odd_of_even_p L hnd he ho).2 i).1.2.2.2
    · have hd := ((lucasUPeriod_dvd_iff L (2 ^ i) _).mp (dvd_refl _)).1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      simpa only [Nat.sub_zero] using injective_two L hP hQ i hi (Nat.zero_le _)
        (by rw [lucasU_zero, Int.cast_zero]; exact hz.symm)
  refine count L _ 1 (by positivity) Nat.one_pos (Nat.coprime_one_right _) hper ?_ r
  intro m t _ hu
  simpa only [Nat.add_sub_cancel_left] using injective_two L hP hQ i hi (Nat.le_add_right m t) hu

end MetaMathlibExt.LucasUniform

namespace MetaMathlibExt

open LucasUniform in
/-- **Uniform distribution of Lucas sequences modulo primes dividing the discriminant.** Let $U$
be the Lucas sequence with integer parameters $P$ and $Q$, where the pair $(P, Q)$ is
nondegenerate, and write $\pi(m)$ and $\rho(m)$ for the period and the restricted period of $U$
modulo $m$; for a positive integer $N$ and a residue $r$ modulo $N$, let $c_N(r)$ be the number of
$k < \pi(N)$ with $U_k \equiv r \pmod N$. Let $p$ be a prime with $p \nmid Q$ and
$p \mid P^2 - 4Q$, and put $E = \lfloor \pi(p) / \rho(p) \rfloor$. Then: (i) $\rho(p) = p$,
$\rho(p) \mid \pi(p)$, and $c_p(r) = E$ for every residue $r$ modulo $p$; (ii) if $p \ge 5$, then
for every $i \ge 1$, $\rho(p^i) = p^i$, $\pi(p^i) = p^i E$, and $c_{p^i}(r) = E$ for every residue
$r$ modulo $p^i$; (iii) if $p = 2$, then $P$ is even, and if moreover $P \equiv 2 \pmod 4$, then
for every $i \ge 1$, $\rho(2^i) = 2^i$, and if in addition $Q \equiv 1 \pmod 4$, then
$c_{2^i}(r) = 1$ for every residue $r$ modulo $2^i$; (iv) if $p = 3$, then $3 \mid P^2 - Q$, and
if $9 \nmid P^2 - Q$, then for every $i \ge 1$, $\rho(3^i) = 3^i$ and $c_{3^i}(r) = E$ for every
residue $r$ modulo $3^i$; (v) if $p = 2$ and the $2$-adic valuation of $P$ is $e \ge 2$, then
$\rho(2^i) = 2^{\max(i + 1 - e, 1)}$ for every $i \ge 1$; (vi) if $p = 3$ and the $3$-adic
valuation of $P^2 - Q$ is $d \ge 2$, then $\rho(3^i) = 3^{\max(i + 1 - d, 1)}$ for every $i \ge 1$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 1.5
(`integers-2024-A36-thm-1-5`). -/
public theorem lucasU_uniform_of_prime_dvd_discr (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (p : ℕ) (hp : p.Prime)
    (hpb : ¬ (p : ℤ) ∣ params.q)
    (hpD : (p : ℤ) ∣ params.p ^ 2 - 4 * params.q) :
    (lucasURestrictedPeriod params p = p ∧
      lucasURestrictedPeriod params p ∣ lucasUPeriod params p ∧
      ∀ r : ZMod p, ((Finset.range (lucasUPeriod params p)).filter
          fun k => (lucasU params k : ZMod p) = r).card =
        lucasUPeriod params p / lucasURestrictedPeriod params p) ∧
    (5 ≤ p → ∀ i, 1 ≤ i →
      lucasURestrictedPeriod params (p ^ i) = p ^ i ∧
      lucasUPeriod params (p ^ i) =
        p ^ i * (lucasUPeriod params p / lucasURestrictedPeriod params p) ∧
      ∀ r : ZMod (p ^ i), ((Finset.range (lucasUPeriod params (p ^ i))).filter
          fun k => (lucasU params k : ZMod (p ^ i)) = r).card =
        lucasUPeriod params p / lucasURestrictedPeriod params p) ∧
    (p = 2 → (2 : ℤ) ∣ params.p ∧
      (params.p ≡ 2 [ZMOD 4] → ∀ i, 1 ≤ i →
        lucasURestrictedPeriod params (2 ^ i) = 2 ^ i ∧
        (-params.q ≡ -1 [ZMOD 4] → ∀ r : ZMod (2 ^ i),
          ((Finset.range (lucasUPeriod params (2 ^ i))).filter
            fun k => (lucasU params k : ZMod (2 ^ i)) = r).card = 1))) ∧
    (p = 3 → (3 : ℤ) ∣ params.p ^ 2 - params.q ∧
      (¬ (9 : ℤ) ∣ params.p ^ 2 - params.q → ∀ i, 1 ≤ i →
        lucasURestrictedPeriod params (3 ^ i) = 3 ^ i ∧
        ∀ r : ZMod (3 ^ i), ((Finset.range (lucasUPeriod params (3 ^ i))).filter
            fun k => (lucasU params k : ZMod (3 ^ i)) = r).card =
          lucasUPeriod params 3 / lucasURestrictedPeriod params 3)) ∧
    (p = 2 → ∀ c, 2 ≤ c → padicValInt 2 params.p = c → ∀ i, 1 ≤ i →
      lucasURestrictedPeriod params (2 ^ i) = 2 ^ max (i + 1 - c) 1) ∧
    (p = 3 → ∀ d, 2 ≤ d → padicValInt 3 (params.p ^ 2 - params.q) = d → ∀ i, 1 ≤ i →
      lucasURestrictedPeriod params (3 ^ i) = 3 ^ max (i + 1 - d) 1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := root_exists hp hpb hpD
  have hr : lucasURestrictedPeriod params p = p := by
    simpa only [pow_one] using (ha.restricted hp 1 le_rfl).trans (by
      rw [pow_one]; exact (lucasRankOfAppearance_properties params).2.2.1 p hp hpD hpb)
  have he : lucasUPeriod params p / lucasURestrictedPeriod params p = orderOf a := by
    rw [hr, ha.period hp, Nat.mul_div_cancel_left _ hp.pos]
  have heven (h : p = 2) : (2 : ℤ) ∣ params.p := by
    subst p
    norm_num at hpD
    have hprime : Prime (2 : ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two
    exact hprime.dvd_of_dvd_pow
      (by simpa using dvd_add hpD (show (2 : ℤ) ∣ 4 * params.q from
        dvd_mul_of_dvd_left (by decide) _) : (2 : ℤ) ∣ params.p ^ 2)
  refine ⟨⟨hr, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, ha.period hp]; exact dvd_mul_right ..
  · rw [he]
    exact count params p (orderOf a) hp.pos (ha.order_pos hp) (ha.coprime hp) (ha.period hp)
      ha.collide
  · intro h5 i hi
    have h2 : p ≠ 2 := by omega
    have rank := rank_odd params p hp h2 hpb hpD (Or.inl h5)
    rw [he, ha.restricted hp i hi, rank i hi]
    exact ⟨rfl, ha.uniform_odd hp h2 hpb rank i hi⟩
  · intro h2
    refine ⟨heven h2, ?_⟩
    subst p
    intro hP i hi
    refine ⟨(ha.restricted hp i hi).trans (rank_two_good params hpb hP i hi), ?_⟩
    exact fun hQ => two_uniform params hnd hP hQ i hi
  · rintro rfl
    have hd : (3 : ℤ) ∣ params.p ^ 2 - params.q := by
      norm_num at hpD
      convert dvd_add hpD (dvd_mul_right (3 : ℤ) params.q) using 1
      ring
    refine ⟨hd, fun h9 i hi => ?_⟩
    have rank := rank_odd params 3 hp (by decide) hpb hpD (Or.inr ⟨rfl, h9⟩)
    rw [he]
    exact ⟨(ha.restricted hp i hi).trans (rank i hi),
      (ha.uniform_odd hp (by decide) hpb rank i hi).2⟩
  · rintro rfl c hc hv i hi
    exact (ha.restricted hp i hi).trans (rank_two params hpb (heven rfl) c (by omega) hv i hi)
  · rintro rfl d hd hv i hi
    exact (ha.restricted hp i hi).trans (rank_three params hpb hpD d hd hv i hi)

end MetaMathlibExt
