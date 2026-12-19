/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Irreducible polynomials with prescribed nonzero root norm

Fix the final extension degree. In each subextension, group elements by minimal polynomial
and raise their norms to the relative degree. Count the same fiber using surjectivity of the
norm and the power map on the cyclic group of base-field units. Möbius inversion on degrees
then counts irreducibles with one specified norm.
-/

namespace Polynomial.IrredNormCount

open Module _root_.Polynomial

private theorem power_fiber (G : Type*) [CommGroup G] [Finite G] [IsCyclic G]
    (c : ℕ) (a : G) :
    Nat.card {u : G // u ^ c = a} =
      if orderOf a ∣ Nat.card G / Nat.gcd c (Nat.card G) then Nat.gcd c (Nat.card G) else 0 := by
  let f : G →* G := powMonoidHom c
  have hmem : a ∈ f.range ↔ orderOf a ∣ Nat.card G / Nat.gcd c (Nat.card G) := by
    rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers,
      IsCyclic.card_powMonoidHom_range, Nat.gcd_comm c]
  split_ifs with h
  · obtain ⟨b, rfl⟩ := hmem.mpr h
    calc
      _ = Nat.card f.ker := Nat.card_congr (f.fiberEquivKer b)
      _ = _ := (IsCyclic.card_powMonoidHom_ker G c).trans (Nat.gcd_comm _ _)
  · have : IsEmpty {u : G // u ^ c = a} := ⟨fun u ↦ h (hmem.mp ⟨u.1, u.2⟩)⟩
    exact Nat.card_of_isEmpty

private theorem scaled_norm_card (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (c : ℕ) (hc : 0 < c) (a : Kˣ) :
    Nat.card {x : L // (Algebra.norm K x) ^ c = (a : K)} =
      Nat.card {u : Kˣ // u ^ c = a} *
        ((Nat.card K ^ Module.finrank K L - 1) / (Nat.card K - 1)) := by
  have : Finite L := Module.finite_of_finite K
  let f : Lˣ →* Kˣ := Units.map (Algebra.norm K)
  have hf : Function.Surjective f := FiniteField.unitsMap_norm_surjective K L
  have hne (x : L) (hx : (Algebra.norm K x) ^ c = (a : K)) : x ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by simpa [hc.ne'] using hx.symm)
  let liftUnits : {x : L // (Algebra.norm K x) ^ c = (a : K)} ≃
      {v : Lˣ // f v ^ c = a} := {
    toFun := fun x ↦ ⟨Units.mk0 x.1 (hne x.1 x.2), Units.ext x.2⟩
    invFun := fun v ↦ ⟨(v.1 : L), congrArg Units.val v.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
  let split : {v : Lˣ // f v ^ c = a} ≃ {u : Kˣ // u ^ c = a} × f.ker := calc
    _ ≃ (Σ u : {u : Kˣ // u ^ c = a}, {v : Lˣ // f v = u.1}) :=
      (Equiv.sigmaSubtypeFiberEquivSubtype f (fun _ ↦ Iff.rfl)).symm
    _ ≃ (Σ _ : {u : Kˣ // u ^ c = a}, f.ker) :=
      Equiv.sigmaCongrRight fun u ↦ MonoidHom.fiberEquivKerOfSurjective hf u.1
    _ ≃ _ := Equiv.sigmaEquivProd _ _
  have hker : Nat.card f.ker = Nat.card Lˣ / Nat.card Kˣ := by
    rw [← Subgroup.card_ker_mul_card_of_surjective hf, Nat.mul_div_cancel _ Nat.card_pos]
  rw [Nat.card_congr (liftUnits.trans split), Nat.card_prod, hker, Nat.card_units,
    Nat.card_units, Module.natCard_eq_pow_finrank (K := K) (V := L)]

private theorem minpoly_fiber (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (f : K[X]) (hm : f.Monic) (hi : Irreducible f)
    (hd : f.natDegree ∣ Module.finrank K L) :
    Nat.card {x : L // minpoly K x = f} = f.natDegree := by
  have : Finite L := Module.finite_of_finite K
  let := Fintype.ofFinite L
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card] at hdiv
  have hs : (f.map (algebraMap K L)).Splits :=
    (FiniteField.isSplittingField_sub L K).splits.of_dvd
      (map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)) (map_dvd _ hdiv)
  calc
    Nat.card {x : L // minpoly K x = f} = Nat.card (f.rootSet L) := by
      apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
      intro x
      rw [mem_rootSet_of_ne hi.ne_zero]
      exact ⟨fun h => h ▸ minpoly.aeval K x,
        fun h => (minpoly.eq_of_irreducible_of_monic hi h hm).symm⟩
    _ = f.natDegree := Nat.card_eq_fintype_card.trans
      (card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi) hs)

open scoped IntermediateField

private abbrev Weighted (K : Type*) [Field K] (s c : ℕ) (a : Kˣ) :=
  {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = s ∧
    ((-1 : K) ^ s * f.coeff 0) ^ c = (a : K)}

private theorem finite_weighted (K : Type*) [Field K] [Finite K] (s c : ℕ) (a : Kˣ) :
    Finite (Weighted K s c a) := by
  let e := (monicEquivDegreeLT (R := K) s).trans (degreeLTEquiv K s).toEquiv
  have := Finite.of_equiv (Fin s → K) e.symm
  exact Finite.of_injective
    (fun f : Weighted K s c a => (⟨f.val, f.prop.1, f.prop.2.2.1⟩ :
      {p : K[X] // p.Monic ∧ p.natDegree = s}))
    (fun _ _ h => Subtype.ext (congrArg (fun p : {p : K[X] // p.Monic ∧ p.natDegree = s} =>
      p.val) h))

private theorem group_roots (K L : Type*) [Field K] [Finite K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (m N : ℕ) (hm : Module.finrank K L = m) (hmN : m ∣ N)
    (hN : 0 < N) (a : Kˣ) :
    Nat.card {x : L // (Algebra.norm K x) ^ (N / m) = (a : K)} =
      ∑ s ∈ m.divisors, s * Nat.card (Weighted K s (N / s) a) := by
  classical
  have hmem (x : L) : (minpoly K x).natDegree ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨hm ▸ minpoly.degree_dvd (.of_finite K x),
      (Nat.pos_of_dvd_of_pos hmN hN).ne'⟩
  have hnorm (x : L) : (Algebra.norm K x) ^ (N / m) =
      ((-1 : K) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0) ^
        (N / (minpoly K x).natDegree) := by
    have hx : IsIntegral K x := .of_finite K x
    have hgen := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
      (IntermediateField.adjoin.powerBasis hx)
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_dim,
      IntermediateField.minpoly_gen] at hgen
    have htower : (minpoly K x).natDegree * Module.finrank K⟮x⟯ L = m := by
      rw [← IntermediateField.adjoin.finrank hx, Module.finrank_mul_finrank, hm]
    have hdiv : N / (minpoly K x).natDegree = Module.finrank K⟮x⟯ L * (N / m) := by
      apply Nat.div_eq_of_eq_mul_left (minpoly.natDegree_pos hx)
      calc N = N / m * m := (Nat.div_mul_cancel hmN).symm
        _ = N / m * ((minpoly K x).natDegree * Module.finrank K⟮x⟯ L) := by rw [htower]
        _ = _ := by ac_rfl
    rw [Algebra.norm_eq_norm_adjoin K x, hgen, ← pow_mul, hdiv]
  let e : {x : L // (Algebra.norm K x) ^ (N / m) = (a : K)} ≃
      (Σ s : ↥m.divisors, Σ f : Weighted K s (N / s) a, {x : L // minpoly K x = f.val}) := {
    toFun := fun ⟨x, hx⟩ => ⟨⟨_, hmem x⟩, ⟨minpoly K x, minpoly.monic (.of_finite K x),
      minpoly.irreducible (.of_finite K x), rfl, (hnorm x).symm.trans hx⟩, ⟨x, rfl⟩⟩
    invFun := fun ⟨_, f, x, hx⟩ => ⟨x, by rw [hnorm, hx, f.prop.2.2.1]; exact f.prop.2.2.2⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨s, hs⟩, ⟨f, hf, hi, hdeg, hw⟩, x, hx⟩
      change minpoly K x = f at hx
      change f.natDegree = s at hdeg
      subst f
      subst s
      rfl }
  have : Finite L := Module.finite_of_finite K
  let (s : ℕ) : Fintype (Weighted K s (N / s) a) :=
    @Fintype.ofFinite _ (finite_weighted K s (N / s) a)
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort m.divisors]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_sigma]
  have hcard (f : Weighted K s (N / s) a) : Nat.card {x : L // minpoly K x = f.val} = s := by
    rw [minpoly_fiber K L f.val f.prop.1 f.prop.2.1, f.prop.2.2.1]
    rw [hm, f.prop.2.2.1]
    exact (Nat.mem_divisors.mp s.prop).1
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

private theorem invert_divisor (N : ℕ) (hN : 0 < N) (F G : ℕ → ℤ)
    (h : ∀ m ∈ N.divisors, (∑ s ∈ m.divisors, G s) = F m) :
    G N = ∑ d ∈ N.divisors, ArithmeticFunction.moebius d * F (N / d) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := G) (g := F)
    {m | m ∣ N} (fun _ _ h₁ h₂ => dvd_trans h₁ h₂)).mp
    (fun m _ hm => h m (Nat.mem_divisors.mpr ⟨hm, hN.ne'⟩)) N hN (dvd_refl N)
  exact hinv.symm.trans
    (Nat.sum_divisorsAntidiagonal (fun d m => ArithmeticFunction.moebius d * F m))

private theorem sign_twice {K : Type*} [Field K] (n : ℕ) (x y : K) :
    (-1 : K) ^ n * x = y ↔ x = (-1 : K) ^ n * y := by
  have h : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by rw [← mul_pow]; simp
  constructor
  · rintro rfl; rw [← mul_assoc, h, one_mul]
  · rintro rfl; rw [← mul_assoc, h, one_mul]

end Polynomial.IrredNormCount

namespace Polynomial

open IrredNormCount

/-- **Monic irreducible polynomials with prescribed nonzero root norm.** For a finite field of
order $q$, fix $n\ge1$ and one element $a\in\mathbb F_q^\times$. Let $I_q(n,a)$ count the monic
irreducible polynomials of degree $n$ whose roots have norm $a$ from the degree-$n$ extension.
Equivalently their constant term is $(-1)^n a$. Put $g_d=\gcd(d,q-1)$. Then

$$n I_q(n,a)=\sum_{\substack{d\mid n\\\operatorname{ord}(a)\mid(q-1)/g_d}}
\mu(d)\,g_d\,\frac{q^{n/d}-1}{q-1}.$$

This counts one prescribed norm, not all norms of the same order; zero is excluded.

Source: D. S. Kim, *A family of sequences with large size and good correlation property
arising from $M$-ary Sidelnikov sequences of period $q^d-1$*,
[arXiv:1009.1225v1](https://arxiv.org/pdf/1009.1225v1), Theorem 5, (12), p. 4, attributed
to Yucas [12, Theorem 3.5]. Kim divides the sum of $\varphi(r)$ by
$n\varphi(\operatorname{ord}(a))$, using the root orders $r$ of exact degree $n$ for which
$r/\gcd(r,(q^n-1)/(q-1))=\operatorname{ord}(a)$. The equivalent Möbius sum over subfield
degrees, with its gcd factor and order condition, is derived here. -/
public theorem natCard_monic_irreducible_rootNorm (K : Type*) [Field K] [Finite K]
    (n : ℕ) (hn : 0 < n) (a : Kˣ) :
    let q := Nat.card K
    let g (d : ℕ) := Nat.gcd d (q - 1)
    (n : ℤ) * (Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧
      f.coeff 0 = (-1 : K) ^ n * (a : K)} : ℤ) =
        ∑ d ∈ n.divisors with orderOf a ∣ (q - 1) / g d,
          ArithmeticFunction.moebius d * g d * (((q ^ (n / d) - 1) / (q - 1) : ℕ) : ℤ) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  let _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let q := Nat.card K
  let g (d : ℕ) := Nat.gcd d (q - 1)
  let G (s : ℕ) : ℤ := (s : ℤ) * (Nat.card (Weighted K s (n / s) a) : ℤ)
  let F (m : ℕ) : ℤ := if orderOf a ∣ (q - 1) / g (n / m) then
    (g (n / m) : ℤ) * (((q ^ m - 1) / (q - 1) : ℕ) : ℤ) else 0
  have hsum (m : ℕ) (hm : m ∈ n.divisors) : ∑ s ∈ m.divisors, G s = F m := by
    have hmN := Nat.dvd_of_mem_divisors hm
    let _ : NeZero m := ⟨(Nat.pos_of_mem_divisors hm).ne'⟩
    let L := FiniteField.Extension K p m
    have hd : Module.finrank K L = m := FiniteField.finrank_extension K p m
    have hc := Nat.div_pos (Nat.divisor_le hm) (Nat.pos_of_mem_divisors hm)
    have hcount := (group_roots K L m n hd hmN hn a).symm.trans (scaled_norm_card K L (n / m) hc a)
    rw [power_fiber Kˣ (n / m) a, Nat.card_units, hd] at hcount
    have hz := congrArg (Nat.cast : ℕ → ℤ) hcount
    by_cases ho : orderOf a ∣ (Nat.card K - 1) / Nat.gcd (n / m) (Nat.card K - 1) <;>
      simpa only [F, G, q, g, ho, ite_true, ite_false, zero_mul, Nat.cast_zero, Nat.cast_sum,
        Nat.cast_mul] using hz
  have hI : G n = (n : ℤ) * (Nat.card {f : K[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧
      f.coeff 0 = (-1 : K) ^ n * (a : K)} : ℤ) := by
    simp only [G, Weighted, Nat.div_self hn, pow_one, sign_twice]
  dsimp only
  rw [← hI, invert_divisor n hn F G hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hdd := Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'
  simp only [F, hdd]
  split_ifs <;> simp [q, g, mul_assoc]

end Polynomial
