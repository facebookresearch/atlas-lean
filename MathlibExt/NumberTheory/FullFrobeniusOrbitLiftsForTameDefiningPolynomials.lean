/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Full-length Frobenius lifts of a tame defining parameter
-/

namespace TameFrobenius
open Finset Function
private lemma periodBlock (l k : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (per : Periodic P l) :
    ((range (k * l)).filter P).card = k * ((range l).filter P).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, range_eq_Ico, ←
      Ico_union_Ico_eq_Ico (Nat.zero_le (k * l)) (Nat.le_add_right ..), filter_union,
      card_union_of_disjoint
        ((Ico_disjoint_Ico_consecutive ..).mono (filter_subset ..) (filter_subset ..)),
      ← range_eq_Ico, ih, Nat.filter_Ico_card_eq_of_periodic (k * l) l P per,
      Nat.count_eq_card_filter_range, Nat.succ_mul]

private lemma crt (M b g r : ℕ) (pos : 0 < M) (hb : b ∣ M) (hg : g ∣ M) :
    ((range M).filter (fun x => b ∣ x ∧ x ≡ r [MOD g])).card =
      if b.gcd g ∣ r then M / (b.lcm g) else 0 := by
  classical
  let l := b.lcm g; have lm : l ∣ M := Nat.lcm_dvd hb hg; by_cases h : b.gcd g ∣ r
  · simp only [h, ite_true]
    have z : 0 ≡ r [MOD b.gcd g] := (Nat.modEq_zero_iff_dvd.mpr h).symm
    let y := Nat.chineseRemainder' z
    have yl : y.val < l :=
      Nat.chineseRemainder'_lt_lcm z (Nat.pos_of_dvd_of_pos hb pos).ne'
        (Nat.pos_of_dvd_of_pos hg pos).ne'
    have iff (x : ℕ) : b ∣ x ∧ x ≡ r [MOD g] ↔ x ≡ y.val [MOD l] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_lcm, ← Nat.modEq_zero_iff_dvd]
      exact
        and_congr ⟨fun e => e.trans y.prop.1.symm, fun e => e.trans y.prop.1⟩
          ⟨fun e => e.trans y.prop.2.symm, fun e => e.trans y.prop.2⟩
    simp_rw [iff]
    have single : ((range l).filter (fun x => x ≡ y.val [MOD l])) = { y.val } := by
      ext x
      rw [mem_filter, mem_range, mem_singleton]
      exact
        ⟨fun ⟨h, e⟩ => e.eq_of_lt_of_lt h yl, fun e => by
          subst x
          exact ⟨yl, Nat.ModEq.rfl⟩⟩
    have g :=
      periodBlock l (M / l) (fun x => x ≡ y.val [MOD l])
        (fun x => by
          apply propext; change (x + l) % l = y.val % l ↔ x % l = y.val % l
          rw [Nat.add_mod_right])
    rw [Nat.div_mul_cancel lm, single, card_singleton, mul_one] at g; exact g
  · simp only [h, ite_false, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr
    intro x hx; obtain ⟨hx, he⟩ := (mem_filter.mp hx).2; apply h
    apply Nat.modEq_zero_iff_dvd.mp
    exact
      (he.of_dvd (Nat.gcd_dvd_right ..)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left ..).trans hx))

private def fixed (p M g r d : ℕ) : Finset ℕ :=
  (range M).filter (fun x => p ^ d * x ≡ x [MOD M] ∧ x ≡ r [MOD g])

private lemma fixedCount (p f g r d : ℕ) (hp : 1 < p) (hf : 0 < f) (hd : d ∣ f)
    (hg : g ∣ p ^ f - 1) :
    let M := p ^ f - 1
    let m := p ^ d - 1
    let b := M / m
    let h := b.gcd g
    (fixed p M g r d).card = if h ∣ r then m * h / g else 0 := by
  intro M m b h; have pos : 0 < M := by dsimp [M]; have := Nat.one_lt_pow hf.ne' hp; omega
  have dp := Nat.pos_of_dvd_of_pos hd hf
  have mp : 0 < m := by dsimp [m]; have := Nat.one_lt_pow dp.ne' hp; omega
  have mM : m ∣ M := (Nat.pow_sub_one_dvd_pow_sub_one_iff hp).mpr hd
  have bm : b * m = M := Nat.div_mul_cancel mM; have bM : b ∣ M := ⟨m, bm.symm⟩
  have gp := Nat.pos_of_dvd_of_pos hg pos
  have iff (x : ℕ) : p ^ d * x ≡ x [MOD M] ↔ b ∣ x := by
    have e : p ^ d = m + 1 := by dsimp [m]; omega
    rw [e, Nat.add_mul, one_mul, Nat.add_modEq_right_iff, ← bm, mul_comm b,
      Nat.mul_dvd_mul_iff_left mp]
  have eq :
    (fixed p M g r d).card = ((range M).filter (fun x => b ∣ x ∧ x ≡ r [MOD g])).card :=
    by unfold fixed; simp_rw [iff]
  rw [eq, crt M b g r pos bM hg]
  change (if h ∣ r then _ else _) = (if h ∣ r then _ else _); split_ifs <;> try rfl
  have l := Nat.lcm_dvd bM hg; have eq := Nat.div_mul_cancel l
  have mult := Nat.gcd_mul_lcm b g; change h * (b.lcm g) = b * g at mult
  have t : (M / (b.lcm g)) * g = m * h := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos bM pos)
    calc
      b * ((M / (b.lcm g)) * g) = (M / (b.lcm g)) * (h * (b.lcm g)) := by rw [mult]; ring
      _ = ((M / (b.lcm g)) * (b.lcm g)) * h := by ring
      _ = b * (m * h) := by rw [eq, ← bm]; ring
  rw [← t, Nat.mul_div_cancel _ gp]

private def step (p M : ℕ) (x : ZMod M) : ZMod M :=
  p * x

private lemma it (p M d : ℕ) (x : ZMod M) : (step p M)^[d] x = (p : ZMod M) ^ d * x := by
  induction d with
  | zero => simp
  | succ d ih => rw [iterate_succ_apply', ih, step, pow_succ]; ring

private noncomputable def len (p M x : ℕ) : ℕ :=
  minimalPeriod (step p M) (x : ZMod M)

private lemma periodic (p M x d : ℕ) : len p M x ∣ d ↔ p ^ d * x ≡ x [MOD M] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, ← it]
  exact isPeriodicPt_iff_minimalPeriod_dvd.symm

private noncomputable def exactSet (p M g r d : ℕ) : Finset ℕ := by
  classical exact (range M).filter (fun x => x ≡ r [MOD g] ∧ len p M x = d)

private lemma inversion (p M g r f : ℕ) (hf : 0 < f) :
    ((exactSet p M g r f).card : ℤ) =
      ∑ u ∈ f.divisorsAntidiagonal,
        (ArithmeticFunction.moebius u.1 : ℤ) * (fixed p M g r u.2).card := by
  classical
  have sums :
    ∀ n > 0,
      ∑ d ∈ n.divisors, ((exactSet p M g r d).card : ℤ) = ((fixed p M g r n).card : ℤ) := by
    intro n hn
    have sum :=
      Finset.card_eq_sum_card_fiberwise (f := len p M) (s := fixed p M g r n) (t :=
        n.divisors)
        (by
          intro x hx
          exact Nat.mem_divisors.mpr ⟨(periodic ..).mpr (mem_filter.mp hx).2.1, hn.ne'⟩)
    have eq (d : ℕ) (hd : d ∈ n.divisors) :
      (fixed p M g r n).filter (fun x => len p M x = d) = exactSet p M g r d := by
      ext x
      simp only [fixed, exactSet, mem_filter, ← periodic]
      have h : d ∣ n := Nat.dvd_of_mem_divisors hd; aesop
    rw [Finset.sum_congr rfl (fun d hd => congrArg Finset.card (eq d hd))] at sum
    exact_mod_cast sum.symm
  simpa only [Int.cast_id] using
    ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := fun d =>
            ((exactSet p M g r d).card : ℤ)) (g := fun n =>
            ((fixed p M g r n).card : ℤ))).mp
        sums f hf).symm

private lemma modulus (p f : ℕ) (hp : 1 < p) (hf : 0 < f) (x : ℕ) :
    len p (p ^ f - 1) x ∣ f := by
  rw [periodic]
  have e : p ^ f = (p ^ f - 1) + 1 := by have := Nat.one_lt_pow hf.ne' hp; omega
  conv_lhs => rw [e, Nat.add_mul, one_mul]; skip
  simpa only [zero_add] using
    Nat.ModEq.add_right x (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (p ^ f - 1) x))

private lemma order (p M g d : ℕ) (hg : g ∣ M) (gp : 0 < g) :
    len p M g ∣ d ↔ len p (M / g) 1 ∣ d := by
  rw [periodic, periodic, mul_one]; let l := M / g
  have e : l * g = M := Nat.div_mul_cancel hg
  change _ ↔ p ^ d ≡ 1 [MOD l]; nth_rw 1 [← e]
  change (p ^ d * g) % (l * g) = g % (l * g) ↔ p ^ d % l = 1 % l
  rw [Nat.mul_mod_mul_right,
    show g % (l * g) = (1 % l) * g by rw [← Nat.mul_mod_mul_right, one_mul],
    Nat.mul_left_inj gp.ne']

private lemma obstruction (p f g : ℕ) (hp : 1 < p) (hf : 0 < f) (hg : g ∣ p ^ f - 1) :
    let M := p ^ f - 1
    (exactSet p M g 0 f).Nonempty ↔ len p (M / g) 1 = f := by
  classical
  intro M; have mp : 0 < M := by dsimp [M]; have := Nat.one_lt_pow hf.ne' hp; omega
  have gp := Nat.pos_of_dvd_of_pos hg mp
  have same : len p M g = len p (M / g) 1 :=
    Nat.dvd_antisymm ((order p M g _ hg gp).mpr dvd_rfl)
      ((order p M g _ hg gp).mp dvd_rfl)
  constructor
  · rintro ⟨x, h⟩; obtain ⟨_, hx, per⟩ := mem_filter.mp h
    obtain ⟨q, eq⟩ := Nat.modEq_zero_iff_dvd.mp hx
    have bound : len p M x ∣ len p M g := by
      rw [periodic, eq]
      simpa only [← mul_assoc] using
        ((periodic p M g _).mp (dvd_refl (len p M g))).mul_right q
    rw [← same, ← per]
    exact Nat.dvd_antisymm (by simpa only [per] using modulus p f hp hf g) bound
  · intro h; refine ⟨g % M, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp), ?_, ?_⟩⟩
    · exact ((Nat.mod_modEq g M).of_dvd hg).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    · rw [← h, ← same]; unfold len; rw [ZMod.natCast_mod]

private def model {K : Type*} [CommRing K] (x : K) : K :=
  x ^ 12 + 6 * x ^ 11 + 27 * x ^ 10 + 80 * x ^ 9 + 195 * x ^ 8 + 366 * x ^ 7 +
                571 * x ^ 6 +
              702 * x ^ 5 +
            1005 * x ^ 4 +
          1140 * x ^ 3 +
        357 * x ^ 2 -
      138 * x +
    44

private lemma normShift {K : Type*} [CommRing K] (a x : K) (q : a ^ 2 - a + 2 = 0) :
    ((x + a) ^ 6 - 5) * ((x + 1 - a) ^ 6 - 5) = model x := by
  let u := x + a; let v := x + 1 - a
  have sum : u + v = 2 * x + 1 := by dsimp [u, v]; ring
  have prod : u * v = x ^ 2 + x + 2 := by dsimp [u, v]; linear_combination -q
  have pair :
    u ^ 6 + v ^ 6 =
      (u + v) ^ 6 - 6 * (u * v) * (u + v) ^ 4 + 9 * (u * v) ^ 2 * (u + v) ^ 2 -
        2 * (u * v) ^ 3 :=
    by ring
  change (u ^ 6 - 5) * (v ^ 6 - 5) = _
  calc
    _ = (u * v) ^ 6 - 5 * (u ^ 6 + v ^ 6) + 25 := by ring
    _ = model x := by rw [pair, sum, prod]; unfold model; ring

private lemma small (r : Fin 6) : (exactSet 5 24 6 r 2).card = if r = 0 then 0 else 4 := by
  classical
  have eq :
    exactSet 5 24 6 r 2 =
      (range 24).filter (fun x => x ≡ r.val [MOD 6] ∧ ¬5 * x ≡ x [MOD 24]) := by
    ext x; have dv := modulus 5 2 (by decide) (by decide) x; change len 5 24 x ∣ 2 at dv
    simp only [exactSet, mem_filter]
    have e : len 5 24 x = 1 ∨ len 5 24 x = 2 :=
      (Nat.dvd_prime (by decide : Nat.Prime 2)).mp dv
    have h : (5 * x ≡ x [MOD 24]) ↔ len 5 24 x ∣ 1 := by
      simpa only [pow_one] using (periodic 5 24 x 1).symm
    rw [h]; rcases e with e | e <;> simp [e]
  rw [eq]
  exact
    (by decide +kernel :
        ∀ r : Fin 6,
          ((range 24).filter (fun x => x ≡ r.val [MOD 6] ∧ ¬5 * x ≡ x [MOD 24])).card =
            if r = 0 then 0 else 4)
      r

/-- **Full-length lifts of a tame Frobenius orbit.**
For a prime $p$, residue degree $f>0$ and tame index $e>0$, put
$M=p^f-1$ and $g=\gcd(e,M)$. A lift of $r$ is a single exponent modulo
$M$ reducing to $r$ modulo $g$. For each divisor $d$ of $f$ put
$m=p^d-1$, $b=M/m$ and $h=\gcd(b,g)$. The $d$th power of Frobenius
fixes $mh/g$ lifts when $h$ divides $r$, and none otherwise. Möbius
inversion gives the number of individual lifts with orbit length $f$.
The zero residue has such a lift precisely when multiplication by $p$
on the cyclic group of order $M/g$ has period $f$ at its generator.

For $p=5$, $e=6$, $f=2$ the six lift counts are $0,4,4,4,4,4$. Zero
therefore requires a shift in the tame defining-polynomial recipe.
The product of the two conjugate shifted sextics gives the monic
degree-twelve polynomial with constant term 44.

Source: J. W. Jones and D. P. Roberts, [A database of local fields](https://arxiv.org/pdf/math/0309309#page=4),
§2.2, Proposition 2.1 and the examples on pp. 3–4. The chapter gives
the tame interpretation and the shifted example; the lift formula follows
by counting fixed exponents. -/
public theorem full_frobenius_orbit_lifts_for_tame_defining_polynomials :
    (∀ (p e f : ℕ),
        p.Prime →
          0 < e →
            ¬p ∣ e →
              0 < f →
                let M := p ^ f - 1
                let g := e.gcd M
                let period (x : ℕ) :=
                  minimalPeriod (fun z : ZMod M => (p : ZMod M) * z) (x : ZMod M)
                let cnt (r d : ℕ) :=
                  let m := p ^ d - 1
                  let h := (M / m).gcd g
                  if h ∣ r then m * h / g else 0
                (∀ r d : ℕ,
                    d ∣ f →
                      ((range M).filter
                            (fun x => p ^ d * x ≡ x [MOD M] ∧ x ≡ r [MOD g])).card =
                        cnt r d) ∧
                  (∀ r : ℕ,
                      (Nat.card { x : Fin M // x.val ≡ r [MOD g] ∧ period x = f } : ℤ) =
                        ∑ u ∈ f.divisorsAntidiagonal,
                          ArithmeticFunction.moebius u.1 * (cnt r u.2 : ℤ)) ∧
                    ((∃ x : Fin M, g ∣ x.val ∧ period x = f) ↔
                      minimalPeriod (fun z : ZMod (M / g) => (p : ZMod (M / g)) * z) 1 =
                        f)) ∧
      (∀ r : Fin 6,
          Nat.card
              { x : Fin 24 //
                x.val ≡ r.val [MOD 6] ∧
                  minimalPeriod (fun z : ZMod 24 => 5 * z) (x.val : ZMod 24) = 2 } =
            if r = 0 then 0 else 4) ∧
        ∀ {K : Type*} [CommRing K] (a x : K),
          a ^ 2 - a + 2 = 0 →
            ((x + a) ^ 6 - 5) * ((x + 1 - a) ^ 6 - 5) =
              x ^ 12 + 6 * x ^ 11 + 27 * x ^ 10 + 80 * x ^ 9 + 195 * x ^ 8 + 366 * x ^ 7 +
                            571 * x ^ 6 +
                          702 * x ^ 5 +
                        1005 * x ^ 4 +
                      1140 * x ^ 3 +
                    357 * x ^ 2 -
                  138 * x +
                44 := by
  classical
  have cc (p M g r f : ℕ) :
    Nat.card { x : Fin M // x.val ≡ r [MOD g] ∧ len p M x = f } =
      (exactSet p M g r f).card := by
    let E : { x : Fin M // x.val ≡ r [MOD g] ∧ len p M x = f } ≃ exactSet p M g r f :=
      { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.isLt, x.prop⟩⟩,
        invFun := fun x =>
          ⟨⟨x.val, mem_range.mp (mem_filter.mp x.prop).1⟩, (mem_filter.mp x.prop).2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨?_, fun r => (cc 5 24 6 r 2).trans (small r), fun a x h => normShift a x h⟩
  intro p e f hp _ _ hf M g per cnt; have hg : g ∣ M := Nat.gcd_dvd_right ..
  refine ⟨fun r d hd => fixedCount p f g r d hp.one_lt hf hd hg, ?_, ?_⟩
  · intro r
    change ((Nat.card { x : Fin M // x.val ≡ r [MOD g] ∧ len p M x = f }) : ℤ) = _
    rw [cc, inversion p M g r f hf]; apply sum_congr rfl; intro u hu
    rw [fixedCount p f g r u.2 hp.one_lt hf
        (Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hu)) hg]
  · have one : len p (M / g) 1 = minimalPeriod (step p (M / g)) 1 := by
      unfold len
      rw [Nat.cast_one]
    change _ ↔ minimalPeriod (step p (M / g)) 1 = f; rw [← one]
    change _ ↔ len p ((p ^ f - 1) / g) 1 = f
    have obs : (exactSet p M g 0 f).Nonempty ↔ len p (M / g) 1 = f :=
      obstruction p f g hp.one_lt hf hg
    apply Iff.trans _ obs; constructor
    · rintro ⟨x, h, k⟩
      exact ⟨x, mem_filter.mpr ⟨mem_range.mpr x.isLt, Nat.modEq_zero_iff_dvd.mpr h, k⟩⟩
    · rintro ⟨x, h⟩; obtain ⟨l, eq, k⟩ := mem_filter.mp h
      exact ⟨⟨x, mem_range.mp l⟩, Nat.modEq_zero_iff_dvd.mp eq, k⟩


end TameFrobenius
