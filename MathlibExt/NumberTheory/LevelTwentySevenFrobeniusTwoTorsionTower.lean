/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionZModProd
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# The extension groups of the level-twenty-seven curve in characteristic two
-/

namespace ModularFrobenius
open PowerSeries CongruenceSubgroup UpperHalfPlane
private abbrev fix {G : Type*} [AddCommGroup G] (F : Module.End ℤ G) (m : ℕ) :
    Submodule ℤ G :=
  (F ^ m - 1).ker

private abbrev tors (G : Type*) [AddCommGroup G] (n : ℕ) : Submodule ℤ G :=
  Submodule.torsionBy ℤ G (n : ℤ)

private abbrev size (r : ℕ) : ℕ :=
  (((-2 : ℤ) ^ r) - 1).natAbs

private lemma expansion (a f : PowerSeries ℂ) (e : f = X * expand 3 (by decide) a)
    (norm : a.constantCoeff = 1) : coeff 1 f = 1 ∧ ∀ n : ℕ, n % 3 ≠ 1 → coeff n f = 0 := by
  rw [e]; constructor
  · rw [coeff_one_mul, coeff_one_X, constantCoeff_expand, norm, constantCoeff_X]; ring
  · intro n h
    cases n with
    | zero => simp
    | succ n =>
      rw [show n + 1 = n + 1 by
      rfl, ← pow_one (X : PowerSeries ℂ), coeff_X_pow_mul]
      apply coeff_expand_of_not_dvd; omega

private lemma frobPower {G : Type*} [AddCommGroup G] (F : Module.End ℤ G)
    (sq : ∀ x : G, F (F x) = (-2 : ℤ) • x) (r : ℕ) (x : G) :
    (F ^ (2 * r)) x = ((-2 : ℤ) ^ r) • x := by
  induction r with
  | zero => simp
  | succ r h =>
    rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, show (F ^ 2) x = F (F x) by rfl, sq,
      map_zsmul, h, pow_succ, mul_smul]
    exact smul_comm _ _ _

private lemma evenFix {G : Type*} [AddCommGroup G] (F : Module.End ℤ G)
    (sq : ∀ x : G, F (F x) = (-2 : ℤ) • x) (r : ℕ) : fix F (2 * r) = tors G (size r) := by
  ext x; change (F ^ (2 * r)) x - x = 0 ↔ (size r : ℤ) • x = 0
  rw [frobPower F sq, ← one_smul ℤ x]; simp only [one_smul]
  rw [←
    show (((-2 : ℤ) ^ r) - 1) • x = ((-2 : ℤ) ^ r) • x - x by
  rw [sub_smul, one_smul]]
  change _ ↔ ((((-2 : ℤ) ^ r - 1).natAbs : ℕ) : ℤ) • x = 0
  rw [natCast_zsmul, natAbs_nsmul_eq_zero]

private lemma oddSize (r : ℕ) (hr : 0 < r) : Odd (size r) := by
  rw [size, Int.natAbs_odd]
  have e : Even ((-2 : ℤ) ^ r) := Even.pow_of_ne_zero (by decide) hr.ne'
  exact e.sub_odd (by decide)

private lemma tracePair (t : ℕ → ℤ) (t0 : t 0 = 2) (t1 : t 1 = 0)
    (rec : ∀ n, t (n + 2) = -2 * t n) (r : ℕ) :
    t (2 * r) = 2 * (-2) ^ r ∧ t (2 * r + 1) = 0 := by
  induction r with
  | zero => simpa using And.intro t0 t1
  | succ r ih =>
    rw [Nat.mul_succ, rec, show 2 * r + 2 + 1 = 2 * r + 1 + 2 by omega, rec, ih.1, ih.2,
      pow_succ]
    constructor <;> ring

private lemma oddForm {G : Type*} [AddCommGroup G] (F : Module.End ℤ G) (m : ℕ)
    (hm : 0 < m) (card : Nat.card (fix F m) = 2 ^ m + 1)
    (we : ∃ a b : ℕ, a ∣ b ∧ a ∣ 2 ^ m - 1 ∧ Nonempty (fix F m ≃+ ZMod a × ZMod b)) :
    Nonempty (fix F m ≃+ ZMod (2 ^ m + 1)) := by
  obtain ⟨a, b, ab, am, ⟨e⟩⟩ := we; have n := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, card] at n
  have ap : a ∣ 2 ^ m + 1 := ⟨b, n⟩
  have d2 : a ∣ 2 := by
    have pos : (0 : ℕ) < 2 ^ m := by positivity
    simpa only [show 2 ^ m + 1 - (2 ^ m - 1) = 2 by omega] using Nat.dvd_sub ap am
  have h1 : a = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp d2 with h | rfl
    · exact h
    · have q := dvd_pow_self 2 hm.ne'; omega
  subst a; rw [one_mul] at n; subst b
  let z : ZMod 1 × ZMod (2 ^ m + 1) ≃+ ZMod (2 ^ m + 1) :=
    { toFun := Prod.snd, invFun := fun x => (0, x),
      left_inv := fun x => Prod.ext (Subsingleton.elim ..) rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl }
  exact ⟨e.trans z⟩

private lemma contain {G : Type*} [AddCommGroup G] (k n : ℕ)
    (e : ZMod k × ZMod k ≃+ tors G k) : tors G k ≤ tors G n ↔ k ∣ n := by
  constructor
  · intro inc; let x := e (1, 0); have h := inc x.prop; change (n : ℤ) • x.val = 0 at h
    have j : (n : ℤ) • x = 0 := Subtype.ext h; have v := congrArg e.symm j
    rw [map_zsmul, map_zero, e.symm_apply_apply] at v; have b := congrArg Prod.fst v
    change (n : ℤ) • (1 : ZMod k) = 0 at b
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at b; exact b
  · rintro ⟨j, rfl⟩ x h; change ((k * j : ℕ) : ℤ) • x = 0; change (k : ℤ) • x = 0 at h
    rw [Nat.cast_mul, mul_comm, mul_smul, h, smul_zero]

private lemma period (k r : ℕ) : 3 ^ (k + 1) ∣ size r ↔ 3 ^ k ∣ r := by
  have t :=
    Int.emultiplicity_pow_sub_pow Nat.prime_three (by decide) (x := -2) (y := 1)
      (by decide) (by decide) r
  norm_num only [Nat.cast_ofNat, one_pow] at t
  rw [show emultiplicity (3 : ℤ) (-3) = 1 from emultiplicity_eq_coe.mpr (by decide)] at t
  change 3 ^ (k + 1) ∣ ((-2 : ℤ) ^ r - 1).natAbs ↔ _
  rw [← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity,
    pow_dvd_iff_le_emultiplicity, t, Nat.cast_add, Nat.cast_one, add_comm (1 : ℕ∞)]
  exact ENat.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)

private lemma oddCannot {G : Type*} [AddCommGroup G] (F : Module.End ℤ G) (m k : ℕ)
    (cyc : Nonempty (fix F m ≃+ ZMod (2 ^ m + 1)))
    (sq : Nonempty (ZMod (3 ^ (k + 1)) × ZMod (3 ^ (k + 1)) ≃+ tors G (3 ^ (k + 1)))) :
    ¬tors G (3 ^ (k + 1)) ≤ fix F m := by
  intro inc; obtain ⟨e⟩ := cyc; obtain ⟨d⟩ := sq
  let j : tors G (3 ^ (k + 1)) →+ fix F m := (Submodule.inclusion inc).toAddMonoidHom
  have ji : Function.Injective j := Submodule.inclusion_injective inc
  have h : IsAddCyclic (ZMod (3 ^ (k + 1)) × ZMod (3 ^ (k + 1))) :=
    isAddCyclic_of_injective ((e.toAddMonoidHom.comp j).comp d.toAddMonoidHom)
      (e.injective.comp (ji.comp d.injective))
  have cop := (AddGroup.isAddCyclic_prod_iff.mp h).2.2
  rw [Nat.card_zmod, Nat.coprime_self] at cop
  have gt : 1 < (3 : ℕ) ^ (k + 1) := one_lt_pow₀ (by decide) (by omega); omega

private lemma first {G : Type*} [AddCommGroup G] (F : Module.End ℤ G)
    (sq : ∀ x : G, F (F x) = (-2 : ℤ) • x)
    (odd : ∀ r, Nonempty (fix F (2 * r + 1) ≃+ ZMod (2 ^ (2 * r + 1) + 1)))
    (tor :
      ∀ k, Nonempty (ZMod (3 ^ (k + 1)) × ZMod (3 ^ (k + 1)) ≃+ tors G (3 ^ (k + 1))))
    (k m : ℕ) : tors G (3 ^ (k + 1)) ≤ fix F m ↔ 2 * 3 ^ k ∣ m := by
  obtain ⟨e⟩ := tor k; rcases Nat.even_or_odd m with h | h
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp h
    rw [evenFix F sq, contain _ _ e, period, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  · obtain ⟨r, rfl⟩ := h; have no := oddCannot F (2 * r + 1) k (odd r) ⟨e⟩
    have nd : ¬2 * 3 ^ k ∣ 2 * r + 1 := fun d =>
      (by omega : ¬2 ∣ 2 * r + 1) ((dvd_mul_right 2 _).trans d)
    exact iff_of_false no nd

/-- **Frobenius at two on the level-twenty-seven curve.** Use the cusp at infinity
as origin. The normalized weight-two eta product at levels three and nine is a
power series in the cube of the nome times the nome, with leading coefficient
one. Thus its second Fourier coefficient is zero. In characteristic two,
Frobenius squared acts as minus two. Over every odd extension of degree $m$
the group is cyclic of order $2^m+1$. Over degree $2r$, for $r>0$, it is a
product of two cyclic groups, each of order $|(-2)^r-1|$. For positive $k$,
the full $3^k$-torsion first occurs over degree $2\cdot3^{k-1}$.

Use the genus-one differential and eta-product identifications, good reduction
at two, and the Eichler–Shimura characteristic equation. Identify points over an
extension with the fixed subgroup of the corresponding Frobenius power, and use
the trace point-count formula. For the two elementary divisors use the Weil
pairing bound that the smaller divides the size of the residue field minus one.
Prime-to-characteristic torsion over the algebraic closure supplies the two
factors at even degrees. At odd degrees the smaller divisor divides both
$2^m-1$ and $2^m+1$, hence is one. The full-torsion threshold also uses the
three-adic valuation of $(-2)^r-1$.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=113),
Corollary 11.8, the genus-one list, Lemma 11.10 and Theorem 11.11, pp. 113–114; see also Theorem
4.21, p. 57. The group structures and the least extension
are deductions for level twenty-seven. -/
public theorem level_twenty_seven_frobenius_two_torsion_tower (f : CuspForm (Gamma0 27) 2)
    (a : PowerSeries ℂ) (eta : qExpansion 1 ⇑f = X * expand 3 (by decide) a)
    (normalized : a.constantCoeff = 1) :
    let q := qExpansion 1 ⇑f
    coeff 1 q = 1 ∧
      (∀ n : ℕ, n % 3 ≠ 1 → coeff n q = 0) ∧
        ∀ (W : WeierstrassCurve (ZMod 2)) [W.IsElliptic] (K : Type) [Field K]
          [Algebra (ZMod 2) K] [IsAlgClosed K] [DecidableEq K],
          let G := (WeierstrassCurve.Affine.baseChange W K).Point
          ∀ (F : Module.End ℤ G) (tr : ℕ → ℤ),
            tr 0 = 2 →
              (tr 1 : ℂ) = coeff 2 q →
                (∀ x : G, F (F x) = tr 1 • F x - (2 : ℤ) • x) →
                  (∀ n, tr (n + 2) = tr 1 * tr (n + 1) - 2 * tr n) →
                    (∀ m : ℕ,
                        0 < m → (Nat.card ((F ^ m - 1).ker) : ℤ) = 2 ^ m + 1 - tr m) →
                      (∀ m : ℕ,
                          0 < m →
                            ∃ a b : ℕ,
                              a ∣ b ∧
                                a ∣ 2 ^ m - 1 ∧
                                  Nonempty ((F ^ m - 1).ker ≃+ ZMod a × ZMod b)) →
                        (∀ x : G, F (F x) = (-2 : ℤ) • x) ∧
                          (∀ r : ℕ,
                              Nonempty
                                ((F ^ (2 * r + 1) - 1).ker ≃+
                                  ZMod (2 ^ (2 * r + 1) + 1))) ∧
                            (∀ r : ℕ,
                                0 < r →
                                  let N := ((-2 : ℤ) ^ r - 1).natAbs
                                  Nonempty ((F ^ (2 * r) - 1).ker ≃+ ZMod N × ZMod N)) ∧
                              (∀ k m : ℕ,
                                  Submodule.torsionBy ℤ G ((3 : ℤ) ^ (k + 1)) ≤
                                      (F ^ m - 1).ker ↔
                                    2 * 3 ^ k ∣ m) ∧
                                ∀ k : ℕ,
                                  IsLeast
                                    {m : ℕ |
                                      0 < m ∧
                                        Submodule.torsionBy ℤ G ((3 : ℤ) ^ (k + 1)) ≤
                                          (F ^ m - 1).ker}
                                    (2 * 3 ^ k) := by
  intro q; obtain ⟨one, sup⟩ := expansion a q eta normalized; refine ⟨one, sup, ?_⟩
  intro W _ K _ _ _ _ G F tr t0 t1 norm rec count weil
  have zero : tr 1 = 0 := by exact_mod_cast t1.trans (sup 2 (by decide))
  have sq (x : G) : F (F x) = (-2 : ℤ) • x := by
    rw [norm, zero, zero_smul, zero_sub]
    exact (neg_smul (2 : ℤ) x).symm
  have tc :=
    tracePair tr t0 zero (fun n => by rw [rec, zero, zero_mul, zero_sub, neg_mul])
  have odd (r : ℕ) : Nonempty (fix F (2 * r + 1) ≃+ ZMod (2 ^ (2 * r + 1) + 1)) := by
    apply oddForm F _ (by omega) _ (weil _ (by omega))
    have eq := count (2 * r + 1) (by omega); rw [(tc r).2, sub_zero] at eq
    exact_mod_cast eq
  have two : (2 : K) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) K) (show (2 : ZMod 2) = 0 by decide)
  have torsion (n : ℕ) (odd : Odd n) : Nonempty (ZMod n × ZMod n ≃+ tors G n) := by
    apply WeierstrassCurve.nonempty_zmod_prod_addEquiv_torsionBy W; obtain ⟨j, hj⟩ := odd
    rw [hj]; push_cast; rw [two, zero_mul, zero_add]; exact one_ne_zero
  have tor (k : ℕ) :
    Nonempty (ZMod (3 ^ (k + 1)) × ZMod (3 ^ (k + 1)) ≃+ tors G (3 ^ (k + 1))) :=
    torsion _ ((by decide : Odd (3 : ℕ)).pow)
  have test (k m : ℕ) :
    Submodule.torsionBy ℤ G ((3 : ℤ) ^ (k + 1)) ≤ (F ^ m - 1).ker ↔ 2 * 3 ^ k ∣ m := by
    simpa only [tors, Nat.cast_pow, Nat.cast_ofNat] using first F sq odd tor k m
  refine ⟨sq, odd, ?_, test, ?_⟩
  · intro r hr N; change Nonempty (fix F (2 * r) ≃+ ZMod (size r) × ZMod (size r))
    rw [evenFix F sq]; exact (torsion _ (oddSize r hr)).map AddEquiv.symm
  · intro k
    exact
      ⟨⟨by positivity, (test _ _).mpr (dvd_refl _)⟩, fun m hm =>
        Nat.le_of_dvd hm.1 ((test _ _).mp hm.2)⟩


end ModularFrobenius
