/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Two surviving prime-power root branches of Lehmer’s polynomial -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def f (x : ℤ) : ℤ :=
  x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1

private noncomputable def quadr (b : ZMod 36497) : Polynomial (ZMod 36497) :=
  Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1

private abbrev K :=
  ZMod 36497

private instance prime36497 : Fact (Nat.Prime 36497) :=
  ⟨by norm_num⟩

private def derivF (x : ℤ) : ℤ :=
  10 * x ^ 9 + 9 * x ^ 8 - 7 * x ^ 6 - 6 * x ^ 5 - 5 * x ^ 4 - 4 * x ^ 3 - 3 * x ^ 2 + 1

private theorem taylor (r d : ℤ) : d ^ 2 ∣ f (r + d) - f r - d * derivF r := by
  refine
    ⟨(45) * r ^ 8 * 1 + (120) * r ^ 7 * d + (36) * r ^ 7 * 1 + (210) * r ^ 6 * d ^ 2 +
                                                                        (84) * r ^ 6 * d +
                                                                      (252) * r ^ 5 * d ^ 3 +
                                                                    (126) * r ^ 5 * d ^ 2 +
                                                                  (-21) * r ^ 5 * 1 +
                                                                (210) * r ^ 4 * d ^ 4 +
                                                              (126) * r ^ 4 * d ^ 3 +
                                                            (-35) * r ^ 4 * d +
                                                          (-15) * r ^ 4 * 1 +
                                                        (120) * r ^ 3 * d ^ 5 +
                                                      (84) * r ^ 3 * d ^ 4 +
                                                    (-35) * r ^ 3 * d ^ 2 +
                                                  (-20) * r ^ 3 * d +
                                                (-10) * r ^ 3 * 1 +
                                              (45) * r ^ 2 * d ^ 6 +
                                            (36) * r ^ 2 * d ^ 5 +
                                          (-21) * r ^ 2 * d ^ 3 +
                                        (-15) * r ^ 2 * d ^ 2 +
                                      (-10) * r ^ 2 * d +
                                    (-6) * r ^ 2 * 1 +
                                  (10) * r * d ^ 7 +
                                (9) * r * d ^ 6 +
                              (-7) * r * d ^ 4 +
                            (-6) * r * d ^ 3 +
                          (-5) * r * d ^ 2 +
                        (-4) * r * d +
                      (-3) * r * 1 +
                    (1) * 1 * d ^ 8 +
                  (1) * 1 * d ^ 7 +
                (-1) * 1 * d ^ 5 +
              (-1) * 1 * d ^ 4 +
            (-1) * 1 * d ^ 3 +
          (-1) * 1 * d ^ 2 +
        (-1) * 1 * d,
      ?_⟩;
  unfold f derivF; ring

private theorem modPoly {m x y : ℤ} (h : Int.ModEq m x y) : Int.ModEq m (f x) (f y) := by
  exact
    ((((((((h.pow 10).add (h.pow 9)).sub (h.pow 7)).sub (h.pow 6)).sub (h.pow 5)).sub
                  (h.pow 4)).sub
              (h.pow 3)).add
          h).add
      (Int.ModEq.refl 1)

private def test (i : ℕ) : Prop :=
  ((i * i + 9258 * i + 1) % 36497 ≠ 0) ∧
    ((i * i + 14802 * i + 1) % 36497 ≠ 0) ∧
      (f i % 36497 = 0 ↔ (i : ℤ) = 4421 ∨ (i : ℤ) = 13045 ∨ (i : ℤ) = 22150 ∨ (i : ℤ) = 26508)

private theorem certC0 : ∀ t : Fin 750, test (0 + t.val) := by unfold test; decide +kernel

private theorem certC1 : ∀ t : Fin 750, test (750 + t.val) := by unfold test; decide +kernel

private theorem certC2 : ∀ t : Fin 750, test (1500 + t.val) := by unfold test; decide +kernel

private theorem certC3 : ∀ t : Fin 750, test (2250 + t.val) := by unfold test; decide +kernel

private theorem certC4 : ∀ t : Fin 750, test (3000 + t.val) := by unfold test; decide +kernel

private theorem certC5 : ∀ t : Fin 750, test (3750 + t.val) := by unfold test; decide +kernel

private theorem certC6 : ∀ t : Fin 750, test (4500 + t.val) := by unfold test; decide +kernel

private theorem certC7 : ∀ t : Fin 750, test (5250 + t.val) := by unfold test; decide +kernel

private theorem certC8 : ∀ t : Fin 750, test (6000 + t.val) := by unfold test; decide +kernel

private theorem certC9 : ∀ t : Fin 750, test (6750 + t.val) := by unfold test; decide +kernel

private theorem certC10 : ∀ t : Fin 750, test (7500 + t.val) := by unfold test; decide +kernel

private theorem certC11 : ∀ t : Fin 750, test (8250 + t.val) := by unfold test; decide +kernel

private theorem certC12 : ∀ t : Fin 750, test (9000 + t.val) := by unfold test; decide +kernel

private theorem certC13 : ∀ t : Fin 750, test (9750 + t.val) := by unfold test; decide +kernel

private theorem certC14 : ∀ t : Fin 750, test (10500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC15 : ∀ t : Fin 750, test (11250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC16 : ∀ t : Fin 750, test (12000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC17 : ∀ t : Fin 750, test (12750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC18 : ∀ t : Fin 750, test (13500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC19 : ∀ t : Fin 750, test (14250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC20 : ∀ t : Fin 750, test (15000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC21 : ∀ t : Fin 750, test (15750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC22 : ∀ t : Fin 750, test (16500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC23 : ∀ t : Fin 750, test (17250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC24 : ∀ t : Fin 750, test (18000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC25 : ∀ t : Fin 750, test (18750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC26 : ∀ t : Fin 750, test (19500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC27 : ∀ t : Fin 750, test (20250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC28 : ∀ t : Fin 750, test (21000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC29 : ∀ t : Fin 750, test (21750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC30 : ∀ t : Fin 750, test (22500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC31 : ∀ t : Fin 750, test (23250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC32 : ∀ t : Fin 750, test (24000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC33 : ∀ t : Fin 750, test (24750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC34 : ∀ t : Fin 750, test (25500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC35 : ∀ t : Fin 750, test (26250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC36 : ∀ t : Fin 750, test (27000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC37 : ∀ t : Fin 750, test (27750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC38 : ∀ t : Fin 750, test (28500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC39 : ∀ t : Fin 750, test (29250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC40 : ∀ t : Fin 750, test (30000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC41 : ∀ t : Fin 750, test (30750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC42 : ∀ t : Fin 750, test (31500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC43 : ∀ t : Fin 750, test (32250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC44 : ∀ t : Fin 750, test (33000 + t.val) := by
  unfold test
  decide +kernel

private theorem certC45 : ∀ t : Fin 750, test (33750 + t.val) := by
  unfold test
  decide +kernel

private theorem certC46 : ∀ t : Fin 750, test (34500 + t.val) := by
  unfold test
  decide +kernel

private theorem certC47 : ∀ t : Fin 750, test (35250 + t.val) := by
  unfold test
  decide +kernel

private theorem certC48 : ∀ t : Fin 497, test (36000 + t.val) := by
  unfold test
  decide +kernel

private theorem cert (n : ℕ) (hn : n ≤ 36496) : test n := by
  by_cases high : 36000 ≤ n
  · let t : Fin 497 := ⟨n - 36000, by omega⟩;
    have e : 36000 + t.val = n := by dsimp [t]; omega
    exact e ▸ certC48 t
  let b : Fin 48 := ⟨n / 750, by omega⟩; let t : Fin 750 := Fin.ofNat 750 n;
  have h : ∀ b : Fin 48, test (750 * b.val + t.val) := by
    intro b; fin_cases b
    · exact certC0 t
    · exact certC1 t
    · exact certC2 t
    · exact certC3 t
    · exact certC4 t
    · exact certC5 t
    · exact certC6 t
    · exact certC7 t
    · exact certC8 t
    · exact certC9 t
    · exact certC10 t
    · exact certC11 t
    · exact certC12 t
    · exact certC13 t
    · exact certC14 t
    · exact certC15 t
    · exact certC16 t
    · exact certC17 t
    · exact certC18 t
    · exact certC19 t
    · exact certC20 t
    · exact certC21 t
    · exact certC22 t
    · exact certC23 t
    · exact certC24 t
    · exact certC25 t
    · exact certC26 t
    · exact certC27 t
    · exact certC28 t
    · exact certC29 t
    · exact certC30 t
    · exact certC31 t
    · exact certC32 t
    · exact certC33 t
    · exact certC34 t
    · exact certC35 t
    · exact certC36 t
    · exact certC37 t
    · exact certC38 t
    · exact certC39 t
    · exact certC40 t
    · exact certC41 t
    · exact certC42 t
    · exact certC43 t
    · exact certC44 t
    · exact certC45 t
    · exact certC46 t
    · exact certC47 t
  have e : 750 * b.val + t.val = n := by change 750 * (n / 750) + n % 750 = n; omega
  exact e ▸ h b

private theorem irr (b : K) (no : ∀ x : K, x * x + b * x + 1 ≠ 0) : Irreducible (quadr b) := by
  have dg : (quadr b).natDegree = 2 := by unfold quadr; compute_degree!
  apply
    (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  apply Multiset.eq_zero_of_forall_notMem; intro x h;
  have e := Polynomial.isRoot_of_mem_roots h; change Polynomial.eval x (quadr b) = 0 at e;
  apply no x
  simpa [quadr, pow_two] using e

private theorem noquad (x : K) : x * x + 9258 * x + 1 ≠ 0 ∧ x * x + 14802 * x + 1 ≠ 0 := by
  have a := cert x.val (by have h := x.val_lt; omega); unfold test at a
  have e (b : ℕ) (n : (x.val * x.val + b * x.val + 1) % 36497 ≠ 0) :
    x * x + (b : K) * x + 1 ≠ 0 := by
    intro h;
    have u : ((x.val * x.val + b * x.val + 1 : ℕ) : K) = 0 := by
      push_cast
      simpa only [ZMod.natCast_zmod_val] using h
    have z := congrArg ZMod.val u;
    change ((x.val * x.val + b * x.val + 1 : ℕ) : K).val = 0 at z
    rw [ZMod.val_natCast] at z; exact n z
  exact ⟨e 9258 a.1, e 14802 a.2.1⟩

private theorem factorG {A : Type*} [CommRing A] (x : A) (h : (36497 : A) = 0) :
    x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 =
      (x + 14347) * (x - 13045) * (x + 9989) ^ 2 * (x - 4421) ^ 2 * (x ^ 2 + 9258 * x + 1) *
        (x ^ 2 + 14802 * x + 1) := by
  linear_combination
    -((1) * x ^ 9 + (5653) * x ^ 8 + (-177531991) * x ^ 7 + (-2281031502413) * x ^ 6 +
                    (574828622720285) * x ^ 5 +
                  (97547677577807622339) * x ^ 4 +
                (114502675139544980221865) * x ^ 3 +
              (-1370473471244948245752990451) * x ^ 2 +
            (-240618319095342633328127) * x ^ 1 +
          (-10000761499865682328) * x ^ 0) *
      h

private theorem fieldF (x : K) :
    x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 =
      (x + 14347) * (x - 13045) * (x + 9989) ^ 2 * (x - 4421) ^ 2 * (x * x + 9258 * x + 1) *
        (x * x + 14802 * x + 1) :=
  by simpa only [pow_two] using factorG x (by decide +kernel)

private theorem roots1 (x : ℤ) :
    (36497 : ℤ) ∣ f x ↔
      x % 36497 = 4421 ∨ x % 36497 = 13045 ∨ x % 36497 = 22150 ∨ x % 36497 = 26508 := by
  let t : ℕ := (x % 36497).toNat
  have lo : 0 ≤ x % 36497 := Int.emod_nonneg _ (by decide)
  have hi : x % 36497 < 36497 := Int.emod_lt_of_pos _ (by decide)
  have e : (t : ℤ) = x % 36497 := Int.toNat_of_nonneg lo
  have h := (cert t (by omega)).2.2
  have cmp : Int.ModEq 36497 x (t : ℤ) := by
    change x % 36497 = (t : ℤ) % 36497
    rw [e, Int.emod_emod]
  have ff := modPoly cmp; change f x % 36497 = f t % 36497 at ff
  rw [Int.dvd_iff_emod_eq_zero, ff]; rw [← e]; exact h

private theorem linear (x r m p : ℤ) (hp : p ∣ m) (hx : x % m = r) :
    m * p ∣ f x ↔ m * p ∣ f r + (m * (x / m)) * derivF r := by
  have h : r + m * (x / m) = x := by rw [← hx, Int.emod_add_mul_ediv]
  obtain ⟨s, hs⟩ := hp;
  have d : m * p ∣ (m * (x / m)) ^ 2 := by use s * (x / m) ^ 2; rw [hs]; ring
  have e := dvd_trans d (taylor r (m * (x / m))); rw [h] at e
  constructor <;> intro hh
  · convert dvd_sub hh e using 1; ring
  · convert dvd_add hh e using 1; ring

private theorem reduced {x r m p : ℤ} (hm : m ≠ 0) (hp : p ∣ m) (hx : x % m = r)
    (hr : m ∣ f r) (h : m * p ∣ f x) : p ∣ f r / m + (x / m) * derivF r := by
  have hl := (linear x r m p hp hx).mp h
  apply (Int.mul_dvd_mul_iff_left hm).mp
  convert hl using 1
  rw [mul_add, Int.mul_ediv_cancel' hr]; ring

private theorem live {x r m p c : ℤ} (hm : m ≠ 0) (hp : p ∣ m) (hx : x % m = r) (hr : m ∣ f r)
    (h : m * p ∣ f x) (hc : p ∣ f r / m + c * derivF r) (gd : p.gcd (derivF r) = 1)
    (lo : 0 ≤ r + m * c) (hi : r + m * c < m * p) : x % (m * p) = r + m * c := by
  have a := reduced hm hp hx hr h
  have d : p ∣ (x / m - c) * derivF r := by convert dvd_sub a hc using 1; ring
  obtain ⟨t, ht⟩ := Int.dvd_of_dvd_mul_left_of_gcd_one d gd
  have z : r + m * (x / m) = x := by rw [← hx, Int.emod_add_mul_ediv]
  have e : Int.ModEq (m * p) (r + m * c) x :=
    Int.modEq_iff_add_fac.mpr ⟨t, by linear_combination z.symm + m * ht⟩
  change (r + m * c) % (m * p) = x % (m * p) at e; rw [Int.emod_eq_of_lt lo hi] at e;
  exact e.symm

private theorem dead {x r m p : ℤ} (hm : m ≠ 0) (hp : p ∣ m) (hx : x % m = r) (hr : m ∣ f r)
    (h : m * p ∣ f x) (hd : p ∣ derivF r) (ng : ¬p ∣ f r / m) : False := by
  have a := reduced hm hp hx hr h;
  have d : p ∣ (x / m) * derivF r := dvd_mul_of_dvd_right hd _
  exact ng (by convert dvd_sub a d using 1; ring)

private theorem level2 (x : ℤ) :
    (1332031009 : ℤ) ∣ f x ↔ x % 1332031009 = 1254816402 ∨ x % 1332031009 = 548864036 := by
  constructor
  · intro h; have d := dvd_trans (by decide : (36497 : ℤ) ∣ 1332031009) h
    rcases (roots1 x).mp d with hx | hx | hx | hx
    · exact
        False.elim
          (dead (p := 36497) (by decide) (by decide) hx (by decide +kernel) h
            (by decide +kernel) (by decide +kernel))
    · left;
      exact
        live (p := 36497) (c := 34381) (by decide) (by decide) hx (by decide +kernel) h
          (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    · right;
      exact
        live (p := 36497) (c := 15038) (by decide) (by decide) hx (by decide +kernel) h
          (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    · exact
        False.elim
          (dead (p := 36497) (by decide) (by decide) hx (by decide +kernel) h
            (by decide +kernel) (by decide +kernel))
  · rintro (h | h)
    · have eq : Int.ModEq 1332031009 x 1254816402 := by
        change x % 1332031009 = 1254816402 % 1332031009; exact h
      exact
        Int.modEq_zero_iff_dvd.mp
          ((modPoly eq).trans (by decide +kernel : Int.ModEq 1332031009 (f 1254816402) 0))
    · have eq : Int.ModEq 1332031009 x 548864036 := by
        change x % 1332031009 = 548864036 % 1332031009; exact h
      exact
        Int.modEq_zero_iff_dvd.mp
          ((modPoly eq).trans (by decide +kernel : Int.ModEq 1332031009 (f 548864036) 0))

private theorem level3 (x : ℤ) :
    (48615135735473 : ℤ) ∣ f x ↔
      x % 48615135735473 = 17604044600337 ∨ x % 48615135735473 = 43454064439634 := by
  constructor
  · intro h; have d := dvd_trans (by decide : (1332031009 : ℤ) ∣ 48615135735473) h
    rcases (level2 x).mp d with hx | hx
    · left;
      exact
        live (p := 36497) (c := 13215) (by decide) (by decide) hx (by decide +kernel) h
          (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    · right;
      exact
        live (p := 36497) (c := 32622) (by decide) (by decide) hx (by decide +kernel) h
          (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  · rintro (h | h)
    · have eq : Int.ModEq 48615135735473 x 17604044600337 := by
        change x % 48615135735473 = 17604044600337 % 48615135735473; exact h
      exact
        Int.modEq_zero_iff_dvd.mp
          ((modPoly eq).trans
            (by decide +kernel : Int.ModEq 48615135735473 (f 17604044600337) 0))
    · have eq : Int.ModEq 48615135735473 x 43454064439634 := by
        change x % 48615135735473 = 43454064439634 % 48615135735473; exact h
      exact
        Int.modEq_zero_iff_dvd.mp
          ((modPoly eq).trans
            (by decide +kernel : Int.ModEq 48615135735473 (f 43454064439634) 0))

/-- **Two surviving prime-power root branches of Lehmer’s polynomial**

Let $f=X^{10}+X^9-X^7-X^6-X^5-X^4-X^3+X+1$ and $p=36497$. Modulo $p$ it factors as
$(X+14347)(X-13045)(X+9989)^2(X-4421)^2(X^2+9258X+1)(X^2+14802X+1)$,
with both quadratic factors irreducible. The four roots modulo $p$ are 4421, 13045, 22150,
and 26508. The repeated roots 4421 and 26508 do not lift even to the square of the prime.

The two remaining roots lift to 1254816402 and 548864036 modulo $p^2$, respectively,
and to 17604044600337 and 43454064439634 modulo $p^3$. These are all the roots at those
two precisions. The two surviving residues are reciprocal at each precision.

Source: Andrew Granville, [Computation at the Heart of Mathematics: Celebrating the Work of David Boyd](https://dms.umontreal.ca/~andrew/PDF/boyd.pdf#page=1),
PIMS Magazine 9.1 (Summer 2005), preprint version, p. 1, the polynomial in the paragraph on
Lehmer’s conjecture. The factorization and the prime-power root classifications are derived here.
-/
public theorem two_surviving_prime_power_root_branches_of_lehmers_polynomial :
    let f (x : ℤ) : ℤ := x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1
    let quadr (b : ZMod 36497) : Polynomial (ZMod 36497) :=
      Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + 1
    (let x : Polynomial (ZMod 36497) := Polynomial.X;
      x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 =
        (x + 14347) * (x - 13045) * (x + 9989) ^ 2 * (x - 4421) ^ 2 * quadr 9258 *
          quadr 14802) ∧
      Irreducible (quadr 9258) ∧
        Irreducible (quadr 14802) ∧
          (∀ x : ℤ,
              ((36497 : ℤ) ∣ f x ↔
                  x % 36497 = 4421 ∨
                    x % 36497 = 13045 ∨ x % 36497 = 22150 ∨ x % 36497 = 26508) ∧
                ((1332031009 : ℤ) ∣ f x ↔
                    x % 1332031009 = 1254816402 ∨ x % 1332031009 = 548864036) ∧
                  ((48615135735473 : ℤ) ∣ f x ↔
                    x % 48615135735473 = 17604044600337 ∨
                      x % 48615135735473 = 43454064439634)) ∧
            (288946750 : ℤ) % 36497 = 1 ∧
              (688723594840718472 : ℤ) % 1332031009 = 1 ∧
                (764967288461234963392556658 : ℤ) % 48615135735473 = 1 := by
  intro f quadr
  refine
    ⟨?_, irr _ (fun x ↦ (noquad x).1), irr _ (fun x ↦ (noquad x).2), fun x ↦
      ⟨roots1 x, level2 x, level3 x⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro x;
  have hz : (36497 : Polynomial K) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (Polynomial.C (R := K)) (show (36497 : K) = 0 by decide +kernel)
  exact factorG x hz

end MetaMathlibExt
