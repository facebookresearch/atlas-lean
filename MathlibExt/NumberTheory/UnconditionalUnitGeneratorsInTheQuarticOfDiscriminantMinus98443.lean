/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.AdjoinRoot
import MathlibExt.RingTheory.MonogenicDiscriminant
import Mathlib

/-! # The two quartic units of discriminant −98443 -/
namespace MetaMathlibExt
namespace Quartic98443
noncomputable section
open Polynomial Matrix NumberField
open scoped NumberField Matrix
private abbrev f : ℚ[X] :=
  X ^ 4 - 2 * X ^ 2 + 3 * X - 7

private abbrev fi : ℤ[X] :=
  X ^ 4 - 2 * X ^ 2 + 3 * X - 7

private abbrev K :=
  AdjoinRoot f

private abbrev t : K :=
  AdjoinRoot.root f

private lemma mon : f.Monic := by dsimp [f]; monicity!

private lemma deg : f.natDegree = 4 := by dsimp [f]; compute_degree!

private lemma mod_three_irred : Irreducible (X ^ 4 - 2 * X ^ 2 + 3 * X - 7 : (ZMod 3)[X]) := by
  let F : (ZMod 3)[X] := X ^ 4 - 2 * X ^ 2 + 3 * X - 7
  have hd : F.natDegree = 4 := by dsimp [F]; compute_degree!
  have hm : F.Monic := by dsimp [F]; monicity!
  change Irreducible F
  apply (hm.irreducible_iff_lt_natDegree_lt (by intro he; simp [he] at hd)).mpr
  intro q hq hsmall hdiv; rw [Finset.mem_Ioc, hd] at hsmall
  by_cases h₁ : q.natDegree = 1
  · let x := -q.coeff 0
    have hroot : q.eval x = 0 := by
      rw [q.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
      have hc : q.coeff 1 = 1 := h₁ ▸ hq.coeff_natDegree
      simp [Finset.sum_range_succ, hc, x]
    have hh := (Polynomial.evalRingHom x).map_dvd hdiv
    change q.eval x ∣ F.eval x at hh; rw [hroot, zero_dvd_iff] at hh
    exact
      (show ∀ t : ZMod 3, t ^ 4 - 2 * t ^ 2 + 3 * t - 7 ≠ 0 by decide) x
        (by simpa [F] using hh)
  · have h₂ : q.natDegree = 2 := by omega
    let a := q.coeff 1; let b := q.coeff 0
    let A := QuadraticAlgebra (ZMod 3) (-b) (-a); let w : A := QuadraticAlgebra.omega
    have H (a b : ZMod 3) :
      let w : QuadraticAlgebra (ZMod 3) (-b) (-a) := QuadraticAlgebra.omega
      w ^ 4 - 2 * w ^ 2 + 3 * w - 7 ≠ 0 := by
      exact
        (show
            ∀ a b : ZMod 3,
              let v : QuadraticAlgebra (ZMod 3) (-b) (-a) := QuadraticAlgebra.omega
              v ^ 4 - 2 * v ^ 2 + 3 * v - 7 ≠ 0
            by decide +kernel)
          a b
    have hc : q.coeff 2 = 1 := h₂ ▸ hq.coeff_natDegree
    have he : q = C b + C a * X + X ^ 2 := by
      nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
      simp [Finset.sum_range_succ, hc, a, b]
    have hz : aeval w q = 0 := by
      rw [he]; simp only [map_add, map_mul, aeval_C, aeval_X, map_pow]
      change (⟨b, 0⟩ : A) + ⟨a, 0⟩ * ⟨0, 1⟩ + (⟨0, 1⟩ : A) ^ 2 = 0
      apply QuadraticAlgebra.ext
      · change b + (a * 0 + (-b) * 0 * 1) + (0 * 0 + (-b) * 1 * 1) = 0; ring
      · change 0 + (a * 1 + 0 * 0 + (-a) * 0 * 1) + (0 * 1 + 1 * 0 + (-a) * 1 * 1) = 0; ring
    have hh := (aeval w).toRingHom.map_dvd hdiv
    change aeval w q ∣ aeval w F at hh; rw [hz, zero_dvd_iff] at hh
    apply H a b;
    simpa only [F, map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_X] using hh

private lemma irr : Irreducible f := by
  let g : ℤ[X] := X ^ 4 - 2 * X ^ 2 + 3 * X - 7
  have hm : g.Monic := by dsimp [g]; monicity!
  have hi : Irreducible g := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) g hm
    simpa [g] using mod_three_irred
  simpa [g, f] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

private def gram : Matrix (Fin 4) (Fin 4) ℤ :=
  !![4, 0, 4, -9; 0, 4, -9, 36; 4, -9, 36, -30; -9, 36, -30, 127]

private def comp : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 0, 0, 7; 1, 0, 0, -3; 0, 1, 0, 2; 0, 0, 1, 0]

private lemma trace_table {K : Type*} [Field K] [Algebra ℚ K] (t : K)
    (e : Module.Basis (Fin 4) ℚ K) (he : ∀ i, e i = t ^ (i : ℕ))
    (ht : t ^ 4 - 2 * t ^ 2 + 3 * t - 7 = 0) :
    ∀ i j : Fin 4, Algebra.trace ℚ K (t ^ (i : ℕ) * t ^ (j : ℕ)) = (gram i j : ℚ) := by
  have hc (j : Fin 4) :
    t * e j = (comp 0 j) • e 0 + (comp 1 j) • e 1 + (comp 2 j) • e 2 + (comp 3 j) • e 3 := by
    simp only [he, Algebra.smul_def]; fin_cases j <;> norm_num [comp]
    all_goals
      first
      | linear_combination ht
      | ring
  have hM : Algebra.leftMulMatrix e t = comp := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, hc]
    fin_cases i <;> simp [Module.Basis.repr_self]
  intro i j; rw [← pow_add, Algebra.trace_eq_matrix_trace e, map_pow, hM]
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma maximal : Algebra.adjoin ℤ { t } = integralClosure ℤ K := by
  classical
  let K := AdjoinRoot f; let t := AdjoinRoot.root f
  let : Fact (Irreducible f) := ⟨irr⟩
  let pb := AdjoinRoot.powerBasis mon.ne_zero
  let : FiniteDimensional ℚ K := pb.finite
  let : NumberField K := NumberField.of_module_finite ℚ K
  have hd : pb.dim = 4 := deg
  let e := pb.basis.reindex (finCongr hd)
  have he (i : Fin 4) : e i = t ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow]; rfl
  have ht : t ^ 4 - 2 * t ^ 2 + 3 * t - 7 = 0 := by simpa [t, f] using AdjoinRoot.eval₂_root f
  have htab := trace_table t e he ht
  have htr :
    Algebra.traceMatrix ℚ (fun i : Fin 4 ↦ t ^ (i : ℕ)) = gram.map (Int.castRingHom ℚ) := by
    ext i j; exact htab i j
  have hD : Algebra.discr ℚ (fun i : Fin 4 ↦ t ^ (i : ℕ)) = -98443 := by
    rw [Algebra.discr_def, htr]; decide +kernel
  have hint : IsIntegral ℤ t := by
    refine ⟨(X ^ 4 - 2 * X ^ 2 + 3 * X - 7 : ℤ[X]), by monicity!, ?_⟩
    change aeval t (X ^ 4 - 2 * X ^ 2 + 3 * X - 7 : ℤ[X]) = 0
    simpa only [map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_X, map_one] using ht
  let u : 𝓞 K := ⟨t, hint⟩
  have htg : Algebra.traceMatrix ℤ (fun i : Fin 4 ↦ u ^ (i : ℕ)) = gram := by
    ext i j; apply Int.cast_injective (α := ℚ)
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.coe_trace_int]
    change Algebra.trace ℚ K ((algebraMap (𝓞 K) K) (u ^ (i : ℕ) * u ^ (j : ℕ))) = _
    rw [map_mul, map_pow, map_pow]; exact htab i j
  have hDz : Algebra.discr ℤ (fun i : Fin 4 ↦ u ^ (i : ℕ)) = -98443 := by
    rw [Algebra.discr_def, htg]; decide +kernel
  have rank : Module.finrank ℤ (𝓞 K) = 4 :=
    (RingOfIntegers.rank K).trans (pb.finrank.trans hd)
  have htop :=
    Algebra.adjoin_eq_top_of_squarefree_discr (Module.finBasisOfFinrankEq ℤ (𝓞 K) rank) u 1 0
      98443 (Int.prime_ofNat_iff.mpr (by norm_num : Nat.Prime 98443)).squarefree
      (by rw [hDz]; decide) (by intro z hz; simpa using hz)
  apply le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hint))
  intro x hx
  let y : 𝓞 K := ⟨x, hx⟩
  have hy : y ∈ Algebra.adjoin ℤ { u } := htop ▸ trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
  obtain ⟨q, hq⟩ := hy
  refine ⟨q, ?_⟩
  have HH := congrArg (algebraMap (𝓞 K) K) hq
  change algebraMap (𝓞 K) K (q.eval₂ (algebraMap ℤ (𝓞 K)) u) = x at HH
  rw [hom_eval₂,
    RingHom.ext_int ((algebraMap (𝓞 K) K).comp (algebraMap ℤ (𝓞 K))) (algebraMap ℤ K)] at HH
  exact HH

private instance quarticIrr : Fact (Irreducible f) :=
  ⟨irr⟩

private noncomputable instance quarticFD : FiniteDimensional ℚ K :=
  (AdjoinRoot.powerBasis mon.ne_zero).finite

private noncomputable instance quarticNF : NumberField K :=
  NumberField.of_module_finite ℚ K

private lemma eqt : t ^ 4 - 2 * t ^ 2 + 3 * t - 7 = 0 := by
  simpa [t, f] using AdjoinRoot.eval₂_root f

private abbrev O :=
  integralClosure ℤ K

private def eval4 {A : Type*} [CommRing A] (a b c d : ℤ) (z : A) : A :=
  a + b * z + c * z ^ 2 + d * z ^ 3

private lemma coords (x : O) : ∃ a b c d : ℤ, x.val = eval4 a b c d t := by
  have H : x.val ∈ integralClosure ℤ K := x.prop;
  rw [← maximal, Algebra.adjoin_singleton_eq_range_aeval] at H; obtain ⟨p, h⟩ := H
  have M : fi.Monic := by dsimp [fi]; monicity!
  have D : fi.natDegree = 4 := by dsimp [fi]; compute_degree!
  have he : (aeval t) fi = 0 := by
    simpa only [fi, map_sub, map_add, map_mul, map_ofNat, map_pow, aeval_X] using eqt
  change (aeval t) p = x.val at h
  let q := p %ₘ fi;
  have Q : q.natDegree < 4 := D ▸ natDegree_modByMonic_lt p M (fun e ↦ by simp [e] at D)
  have div := congrArg (aeval t) (modByMonic_add_div p fi);
  rw [map_add, map_mul, he, zero_mul, add_zero, h] at div
  use q.coeff 0, q.coeff 1, q.coeff 2, q.coeff 3; rw [← div]; change (aeval t) q = _;
  nth_rw 1 [q.as_sum_range_C_mul_X_pow' (n := 4) Q]; simp [Finset.sum_range_succ, eval4]

private abbrev poly {A : Type*} [CommRing A] (x : A) :=
  x ^ 4 - 2 * x ^ 2 + 3 * x - 7

private def near (x a e : ℝ) : Prop :=
  |x - a| ≤ e

private lemma nadd {x a e y b f : ℝ} (X : near x a e) (Y : near y b f) :
    near (x + y) (a + b) (e + f) := by
  unfold near at *;
  rw [show x + y - (a + b) = (x - a) + (y - b) by ring];
  exact (abs_add_le ..).trans (add_le_add X Y)

private lemma nneg {x a e : ℝ} (X : near x a e) : near (-x) (-a) e := by
  unfold near at *;
  rw [show -x - -a = -(x - a) by ring, abs_neg]; exact X

private lemma nmul {x a e y b f : ℝ} (X : near x a e) (Y : near y b f) :
    near (x * y) (a * b) (|a| * f + e * |b| + e * f) := by
  unfold near at *; have E : 0 ≤ e := (abs_nonneg _).trans X;
  have L : 0 ≤ f := (abs_nonneg _).trans Y
  rw [show x * y - a * b = a * (y - b) + (x - a) * b + (x - a) * (y - b) by ring];
  calc
    _ ≤ (|a * (y - b)| + |(x - a) * b|) + |(x - a) * (y - b)| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by simp only [abs_mul]; gcongr

private lemma nweak {x a e b f : ℝ} (X : near x a e) (h : e + |a - b| ≤ f) : near x b f := by
  unfold near at *; rw [show x - b = (x - a) + (a - b) by ring];
  exact (abs_add_le ..).trans ((add_le_add_left X _).trans h)

private abbrev rl : ℝ :=
  -21952517309 / 10000000000

private abbrev rh : ℝ :=
  -21952517308 / 10000000000

private abbrev sl : ℝ :=
  16557430967 / 10000000000

private abbrev sh : ℝ :=
  16557430968 / 10000000000

private lemma roots :
    ∃ r s : ℝ, rl ≤ r ∧ r ≤ rh ∧ sl ≤ s ∧ s ≤ sh ∧ poly r = 0 ∧ poly s = 0 := by
  have c : Continuous (poly (A := ℝ)) := by unfold poly; fun_prop
  obtain ⟨r, R, E⟩ :=
    intermediate_value_Icc' (show rl ≤ rh by norm_num [rl, rh]) c.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (poly rh) (poly rl) by constructor <;> norm_num [rh, rl, poly]);
  obtain ⟨s, S, T⟩ :=
    intermediate_value_Icc (show sl ≤ sh by norm_num [sl, sh]) c.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (poly sl) (poly sh) by constructor <;> norm_num [sl, sh, poly]);
  exact ⟨r, s, R.1, R.2, S.1, S.2, E, T⟩

private abbrev rc (r s : ℝ) :=
  -(r + s) / 2

private abbrev tc (r s : ℝ) :=
  r ^ 2 + r * s + s ^ 2 - 2

private abbrev ic (r s : ℝ) :=
  Real.sqrt (tc r s - (rc r s) ^ 2)

private abbrev zc (r s : ℝ) : ℂ :=
  ⟨rc r s, ic r s⟩

private lemma rcnear {r s : ℝ} (R : rl ≤ r ∧ r ≤ rh) (S : sl ≤ s ∧ s ≤ sh) :
    near (rc r s) (269754317 / 1000000000) (1 / 1000000000) := by
  rw [near, abs_le];
  dsimp only [rc, rl, rh, sl, sh] at *; constructor <;> linarith [R.1, R.2, S.1, S.2]

private lemma cnroot {r s : ℝ} (R : poly r = 0) (S : poly s = 0) (ne : r ≠ s)
    (pos : 0 < tc r s - (rc r s) ^ 2) : poly (zc r s) = 0 := by
  have V : (r + s) * (r ^ 2 + s ^ 2 - 2) + 3 = 0 := by
    apply mul_left_cancel₀ (a := r - s) (sub_ne_zero.mpr ne); rw [mul_zero];
    unfold poly at R S; linear_combination R - S
  have K : r * s * tc r s = -7 := by
    dsimp [tc]; dsimp [poly] at R;
    linear_combination -R + r * V
  have Y : (ic r s) ^ 2 = tc r s - (rc r s) ^ 2 := Real.sq_sqrt pos.le
  have A : (zc r s) ^ 2 + ((r + s : ℝ) : ℂ) * (zc r s) + (tc r s : ℂ) = 0 := by
    apply Complex.ext <;> simp [zc, pow_two, Complex.mul_re, Complex.mul_im] <;>
        dsimp [rc] at * <;>
      nlinarith [Y]
  have f1 : (r + s) * (tc r s - r * s) = -3 := by dsimp [tc]; linear_combination V
  have J : ((r + s : ℝ) : ℂ) * ((tc r s : ℂ) - (r : ℂ) * s) = -3 := by exact_mod_cast f1
  have K' : (r : ℂ) * s * (tc r s : ℂ) = -7 := by exact_mod_cast K
  have W : (tc r s : ℂ) - ((r + s : ℝ) : ℂ) ^ 2 + (r : ℂ) * s = -2 := by
    dsimp [tc];
    push_cast; ring
  generalize (zc r s) = x at *; dsimp [poly]; push_cast at A J W K';
  linear_combination (x - r) * (x - s) * A + x * J - x ^ 2 * W - K'

private lemma archData {r s : ℝ} (ra : rl ≤ r ∧ r ≤ rh) (sa : sl ≤ s ∧ s ≤ sh) :
    0 < tc r s - (rc r s) ^ 2 ∧
      |1000 * (r) - (-2195)| ≤ 1 ∧
        |1000 * (r ^ 2) - (4819)| ≤ 1 ∧
          |1000 * (r ^ 3) - (-10579)| ≤ 1 ∧
            |1000 * (s) - (1656)| ≤ 1 ∧
              |1000 * (s ^ 2) - (2741)| ≤ 1 ∧
                |1000 * (s ^ 3) - (4539)| ≤ 1 ∧
                  |1000 * (rc r s) - (270)| ≤ 1 ∧
                    |1000 * ((rc r s) ^ 2 - (ic r s) ^ 2) - (-1780)| ≤ 1 ∧
                      |1000 * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2) - (-1480)| ≤ 1 ∧
                        |1000 * (ic r s) - (1361)| ≤ 1 ∧
                          |1000 * (2 * rc r s * ic r s) - (734)| ≤ 1 ∧
                            |1000 * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3) - (-2225)| ≤
                                1 ∧
                              (-31 : ℝ) ≤ r ^ 3 - 2 * r ^ 2 + 3 * r - 4 ∧
                                r ^ 3 - 2 * r ^ 2 + 3 * r - 4 ≤ -30 ∧
                                  (1 / 5 : ℝ) ≤ r ^ 3 - 4 * r + 2 ∧
                                    r ^ 3 - 4 * r + 2 ≤ 21 / 100 ∧
                                      (1 / 43 : ℝ) ≤ s ^ 3 - 2 * s ^ 2 + 3 * s - 4 ∧
                                        s ^ 3 - 2 * s ^ 2 + 3 * s - 4 ≤ 24 / 1000 ∧
                                          (-84 / 1000 : ℝ) ≤ s ^ 3 - 4 * s + 2 ∧
                                            s ^ 3 - 4 * s + 2 ≤ -1 / (121 / 10) := by
  have R : near r ((-21952517 / 10000000)) ((1 / 10000000)) := by
    rw [near, abs_le];
    dsimp only [rl, rh] at *; constructor <;> linarith [ra.1, ra.2, sa.1, sa.2]
  have S : near s ((16557431 / 10000000)) ((1 / 10000000)) := by
    rw [near, abs_le];
    dsimp only [sl, sh] at *; constructor <;> linarith [ra.1, ra.2, sa.1, sa.2]
  have C : near (rc r s) ((2697543 / 10000000)) ((1 / 10000000)) := by
    rw [near, abs_le];
    dsimp only [rc, rl, rh, sl, sh] at *; constructor <;> linarith [ra.1, ra.2, sa.1, sa.2]
  have e1 : near (r * r) ((481913 / 100000)) ((233 / 500000000)) := by
    apply nweak (nmul R R);
    norm_num
  have e2 : near (s * s) ((6853713 / 2500000)) ((69 / 200000000)) := by
    apply nweak (nmul S S); norm_num
  have e3 : near (r * s) ((-36347729 / 10000000)) ((431 / 1000000000)) := by
    apply nweak (nmul R S); norm_num
  have e4 : near ((rc r s) * (rc r s)) ((363837 / 5000000)) ((9 / 125000000)) := by
    apply nweak (nmul C C); norm_num
  have e5 : near ((r * r) * r) ((-105792033 / 10000000)) ((153 / 100000000)) := by
    apply nweak (nmul e1 R); norm_num
  have e6 : near ((s * s) * s) ((2836997 / 625000)) ((17 / 20000000)) := by
    apply nweak (nmul e2 S); norm_num
  have e7 : near ((r * r) + (r * s)) ((11843571 / 10000000)) ((449 / 500000000)) := by
    apply nweak (nadd e1 e3); norm_num
  have e8 :
    near (((r * r) + (r * s)) + (s * s)) ((39258423 / 10000000)) ((311 / 250000000)) := by
    apply nweak (nadd e7 e2); norm_num
  have e9 :
    near ((((r * r) + (r * s)) + (s * s)) - ((rc r s) * (rc r s))) ((38530749 / 10000000))
      ((1317 / 1000000000)) :=
    by rw [sub_eq_add_neg]; apply nweak (nadd e8 (nneg e4)); norm_num
  have hD := abs_le.mp e9
  have T :
    (136127600 / 100000000 : ℝ) ^ 2 ≤ tc r s - (rc r s) ^ 2 ∧
      tc r s - (rc r s) ^ 2 ≤ (136127800 / 100000000 : ℝ) ^ 2 :=
    by dsimp [tc]; constructor <;> nlinarith [hD.1, hD.2]
  have pos : 0 < tc r s - (rc r s) ^ 2 := by nlinarith [T.1]
  have D : near (ic r s) ((1361277 / 1000000)) ((1 / 500000)) := by
    rw [near, abs_le];
    have H := Real.sq_sqrt pos.le; have P := Real.sqrt_nonneg (tc r s - (rc r s) ^ 2);
    change (ic r s) ^ 2 = _ at H; change 0 ≤ ic r s at P; constructor <;> nlinarith [T.1, T.2]
  have e10 : near ((ic r s) * (ic r s)) ((18530751 / 10000000)) ((219 / 40000000)) := by
    apply nweak (nmul D D); norm_num
  have e11 : near ((rc r s) * (ic r s)) ((3672103 / 10000000)) ((7 / 10000000)) := by
    apply nweak (nmul C D); norm_num
  have e12 :
    near (((rc r s) * (rc r s)) - ((ic r s) * (ic r s))) ((-17803077 / 10000000))
      ((1387 / 250000000)) :=
    by rw [sub_eq_add_neg]; apply nweak (nadd e4 (nneg e10)); norm_num
  have e13 :
    near (((rc r s) * (ic r s)) + ((rc r s) * (ic r s))) ((3672103 / 5000000))
      ((1401 / 1000000000)) :=
    by apply nweak (nadd e11 e11); norm_num
  have e14 :
    near ((((rc r s) * (rc r s)) - ((ic r s) * (ic r s))) * (rc r s)) ((-4802457 / 10000000))
      ((859 / 500000000)) :=
    by apply nweak (nmul e12 C); norm_num
  have e15 :
    near ((((rc r s) * (ic r s)) + ((rc r s) * (ic r s))) * (ic r s)) ((9997499 / 10000000))
      ((681 / 200000000)) :=
    by apply nweak (nmul e13 D); norm_num
  have e16 :
    near
      (((((rc r s) * (rc r s)) - ((ic r s) * (ic r s))) * (rc r s)) -
        ((((rc r s) * (ic r s)) + ((rc r s) * (ic r s))) * (ic r s)))
      ((-3699989 / 2500000)) ((1281 / 250000000)) :=
    by rw [sub_eq_add_neg]; apply nweak (nadd e14 (nneg e15)); norm_num
  have e17 :
    near ((((rc r s) * (rc r s)) - ((ic r s) * (ic r s))) * (ic r s)) ((-24234919 / 10000000))
      ((5569 / 500000000)) :=
    by apply nweak (nmul e12 D); norm_num
  have e18 :
    near ((((rc r s) * (ic r s)) + ((rc r s) * (ic r s))) * (rc r s)) ((1981131 / 10000000))
      ((467 / 1000000000)) :=
    by apply nweak (nmul e13 C); norm_num
  have e19 :
    near
      (((((rc r s) * (rc r s)) - ((ic r s) * (ic r s))) * (ic r s)) +
        ((((rc r s) * (ic r s)) + ((rc r s) * (ic r s))) * (rc r s)))
      ((-5563447 / 2500000)) ((5803 / 500000000)) :=
    by apply nweak (nadd e17 e18); norm_num
  refine ⟨pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have H := abs_le.mp R; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e1; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e5; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp S; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e2; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e6; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp C; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e12; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e16; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp D; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e13; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have H := abs_le.mp e19; rw [abs_le]; constructor <;> linarith only [H.1, H.2]
  · have h0 := abs_le.mp R; have h1 := abs_le.mp e1; have h2 := abs_le.mp e5;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp R; have h1 := abs_le.mp e1; have h2 := abs_le.mp e5;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp R; have h1 := abs_le.mp e1; have h2 := abs_le.mp e5;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp R; have h1 := abs_le.mp e1; have h2 := abs_le.mp e5;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp S; have h1 := abs_le.mp e2; have h2 := abs_le.mp e6;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp S; have h1 := abs_le.mp e2; have h2 := abs_le.mp e6;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp S; have h1 := abs_le.mp e2; have h2 := abs_le.mp e6;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  · have h0 := abs_le.mp S; have h1 := abs_le.mp e2; have h2 := abs_le.mp e6;
    linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

private def det3 (a b c d e f g h i : ℤ) :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

private def norm4 (a b c d : ℤ) : ℤ :=
  let e := 7 * d;
  let f := a - 3 * d;
  let g := b + 2 * d;
  let h := c
  let i := 7 * h;
  let j := e - 3 * h;
  let k := f + 2 * h;
  let l := g
  let m := 7 * l;
  let n := i - 3 * l;
  let o := j + 2 * l;
  let p := k
  a * det3 f j n g k o h l p - e * det3 b j n c k o d l p + i * det3 b f n c g o d h p -
    m * det3 b f j c g k d h l

private def screen (a b c d : ℤ) : Prop :=
  |1000 * a - 2195 * b + 4819 * c - 10579 * d| ≤ 13025 ∧
    |1000 * a + 1656 * b + 2741 * c + 4539 * d| ≤ 23025 ∧
      |1000 * a + 270 * b - 1780 * c - 1480 * d| ≤ 4025 ∧
        |1361 * b + 734 * c - 2225 * d| ≤ 4025

private def winners (a b c d : ℤ) : Prop :=
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
      (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨ (a = -3 ∧ b = -1 ∧ c = -1 ∧ d = -1)

private lemma enumeration :
    ∀ i : Fin 25,
      ∀ j : Fin 11,
        ∀ k : Fin 11,
          ∀ l : Fin 7,
            let a : ℤ := i.val - 12;
            let b : ℤ := j.val - 5;
            let c : ℤ := k.val - 5;
            let d : ℤ := l.val - 3
            screen a b c d → |norm4 a b c d| = 1 → winners a b c d :=
  by dsimp only [screen, winners]; decide +kernel

private lemma filterBox {a b c d : ℤ} (A : |a| ≤ 12) (B : |b| ≤ 5) (C : |c| ≤ 5) (D : |d| ≤ 3)
    (S : screen a b c d) (N : |norm4 a b c d| = 1) : winners a b c d := by
  rw [abs_le] at A B C D
  let i : Fin 25 := ⟨(a + 12).toNat, by omega⟩; let j : Fin 11 := ⟨(b + 5).toNat, by omega⟩;
  let k : Fin 11 := ⟨(c + 5).toNat, by omega⟩; let l : Fin 7 := ⟨(d + 3).toNat, by omega⟩
  have H := enumeration i j k l; dsimp only [i, j, k, l] at H;
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at H;
  simpa using H (by simpa using S) (by simpa using N)

private def U0 {A : Type*} [CommRing A] (z : A) : A :=
  z ^ 3 - 2 * z ^ 2 + 3 * z - 4

private def V0 {A : Type*} [CommRing A] (z : A) : A :=
  z ^ 3 - 4 * z + 2

private def thetaO : O :=
  ⟨t, by
    change t ∈ integralClosure ℤ K; rw [← maximal];
    exact Algebra.self_mem_adjoin_singleton ℤ t⟩

private def U : Oˣ :=
  ⟨U0 thetaO, (12 + 2 * thetaO + 5 * thetaO ^ 2 + 3 * thetaO ^ 3), by
    apply Subtype.ext;
    change U0 t * (12 + 2 * t + 5 * t ^ 2 + 3 * t ^ 3) = 1; dsimp [U0];
    linear_combination (3 * t ^ 2 - t + 7) * eqt, by
    rw [mul_comm]; apply Subtype.ext;
    change U0 t * (12 + 2 * t + 5 * t ^ 2 + 3 * t ^ 3) = 1; dsimp [U0];
    linear_combination (3 * t ^ 2 - t + 7) * eqt⟩

private def V : Oˣ :=
  ⟨V0 thetaO, -(3 + thetaO + thetaO ^ 2 + thetaO ^ 3), by
    apply Subtype.ext;
    change V0 t * (-(3 + t + t ^ 2 + t ^ 3)) = 1; dsimp [V0];
    linear_combination (-t ^ 2 - t + 1) * eqt, by
    rw [mul_comm]; apply Subtype.ext;
    change V0 t * (-(3 + t + t ^ 2 + t ^ 3)) = 1; dsimp [V0];
    linear_combination (-t ^ 2 - t + 1) * eqt⟩

private def emb {A : Type*} [Field A] [Algebra ℚ A] (z : A) (H : poly z = 0) : K →ₐ[ℚ] A :=
  AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ A) z (by simpa [poly, f] using H)

private lemma embt {A : Type*} [Field A] [Algebra ℚ A] (z : A) (H : poly z = 0) :
    emb z H t = z :=
  AdjoinRoot.liftAlgHom_root ..

private def evalUnit {A : Type*} [Field A] [Algebra ℚ A] (z : A) (H : poly z = 0) :
    Oˣ →* Aˣ :=
  Units.map ((emb z H).toRingHom.comp O.val.toRingHom).toMonoidHom

private lemma evalU {A : Type*} [Field A] [Algebra ℚ A] (z : A) (H : poly z = 0) :
    ((evalUnit z H U).val : A) = U0 z := by
  change emb z H (U0 t) = _;
  simp [U0, embt, map_ofNat]

private lemma evalV {A : Type*} [Field A] [Algebra ℚ A] (z : A) (H : poly z = 0) :
    ((evalUnit z H V).val : A) = V0 z := by
  change emb z H (V0 t) = _;
  simp [V0, embt, map_ofNat]

private def logs {A : Type*} [NormedField A] [Algebra ℚ A] (z : A) (H : poly z = 0) (w : Oˣ) :
    ℝ :=
  Real.log ‖(evalUnit z H w).val‖

private lemma lm {A : Type*} [NormedField A] [Algebra ℚ A] (z : A) (H : poly z = 0)
    (w v : Oˣ) : logs z H (w * v) = logs z H w + logs z H v := by
  simp [logs, map_mul, norm_mul, Real.log_mul]

private lemma lp {A : Type*} [NormedField A] [Algebra ℚ A] (z : A) (H : poly z = 0) (w : Oˣ)
    (n : ℤ) : logs z H (w ^ n) = n * logs z H w := by
  simp [logs, map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow]

private lemma evcoords {A : Type*} [Field A] [Algebra ℚ A] (z : A) (H : poly z = 0)
    (a b c d : ℤ) : emb z H (eval4 a b c d t) = eval4 a b c d z := by simp [eval4, embt]

private def mat4 {A : Type*} [CommRing A] (a b c d : A) : Matrix (Fin 4) (Fin 4) A :=
  !![a, 7 * d, 7 * c, 7 * (b + 2 * d);
    b, a - 3 * d, 7 * d - 3 * c, 7 * c - 3 * (b + 2 * d);
    c, b + 2 * d, a - 3 * d + 2 * c, 7 * d - 3 * c + 2 * (b + 2 * d);
    d, c, b + 2 * d, a - 3 * d + 2 * c]

private lemma det4 (a b c d : ℤ) : (mat4 a b c d).det = norm4 a b c d := by
  rw [Matrix.det_succ_row_zero];
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, mat4, norm4,
    det3];
  ring

private lemma mulVand (rr : Fin 4 → ℂ) (H : ∀ i, poly (rr i) = 0) (a b c d : ℤ) :
    Matrix.vandermonde rr * mat4 (a : ℂ) b c d =
      Matrix.diagonal (fun i ↦ eval4 a b c d (rr i)) * Matrix.vandermonde rr :=
  by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_four];
  simp only [Matrix.vandermonde_apply]; have ht := H i; dsimp [poly] at ht;
  fin_cases j <;> norm_num [mat4, eval4] <;>
    first
    |
      (solve
        | ring)
    | linear_combination -(d : ℂ) * ht
    | linear_combination -((c : ℂ) + d * (rr i)) * ht
    | linear_combination -((b : ℂ) + 2 * d + c * rr i + d * (rr i) ^ 2) * ht

private lemma normFactor {r s : ℝ} (R : poly r = 0) (S : poly s = 0) (ne : r ≠ s)
    (pos : 0 < tc r s - (rc r s) ^ 2) (a b c d : ℤ) :
    (norm4 a b c d : ℝ) = eval4 a b c d r * eval4 a b c d s * ‖eval4 a b c d (zc r s)‖ ^ 2 := by
  let z := zc r s; let rr : Fin 4 → ℂ := ![(r : ℂ), (s : ℂ), z, star z]
  have Z := cnroot R S ne pos;
  have cz : poly (star z) = 0 := by have J := congrArg star Z; simpa [poly, z] using J
  have A : ∀ i, poly (rr i) = 0 := by
    intro i; fin_cases i
    · change poly (r : ℂ) = 0; dsimp [poly]; exact_mod_cast R
    · change poly (s : ℂ) = 0; dsimp [poly]; exact_mod_cast S
    · exact Z
    · exact cz
  have iz : 0 < z.im := Real.sqrt_pos.mpr pos;
  have nr : (r : ℂ) ≠ (s : ℂ) := by exact_mod_cast ne
  have nc (x : ℝ) : (x : ℂ) ≠ z := by
    intro e; have h := congrArg Complex.im e; change 0 = z.im at h; linarith
  have nd (x : ℝ) : (x : ℂ) ≠ star z := by
    intro e; have h := congrArg Complex.im e; change 0 = -z.im at h; linarith
  have ns : z ≠ star z := by
    intro e; have h := congrArg Complex.im e; change z.im = -z.im at h; linarith
  have inj : Function.Injective rr := by
    intro i j e; fin_cases i <;> fin_cases j
    · rfl
    · exact (nr e).elim
    · exact ((nc r) e).elim
    · exact ((nd r) e).elim
    · exact (nr e.symm).elim
    · rfl
    · exact ((nc s) e).elim
    · exact ((nd s) e).elim
    · exact ((nc r) e.symm).elim
    · exact ((nc s) e.symm).elim
    · rfl
    · exact (ns e).elim
    · exact ((nd r) e.symm).elim
    · exact ((nd s) e.symm).elim
    · exact (ns e.symm).elim
    · rfl
  have D := congrArg Matrix.det (mulVand rr A a b c d);
  simp only [Matrix.det_mul, Matrix.det_diagonal] at D; rw [mul_comm (∏ i, _) _] at D;
  have J := mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr inj) D
  have C : mat4 (a : ℂ) b c d = (mat4 a b c d).map (Int.castRingHom ℂ) := by
    ext i j;
    fin_cases i <;> fin_cases j <;> simp [mat4]
  rw [C] at J; have JJ := RingHom.map_det (Int.castRingHom ℂ) (mat4 a b c d);
  change ((mat4 a b c d).det : ℂ) = ((mat4 a b c d).map (Int.castRingHom ℂ)).det at JJ;
  rw [← JJ, det4, Fin.prod_univ_four] at J; change ((norm4 a b c d : ℤ) : ℂ) = _ at J;
  have T : eval4 a b c d (star z) = star (eval4 a b c d z) := by simp [eval4]
  change
    _ =
      eval4 a b c d (r : ℂ) * eval4 a b c d (s : ℂ) * eval4 a b c d z *
        eval4 a b c d (star z) at J;
  have P : eval4 a b c d z * star (eval4 a b c d z) = (‖eval4 a b c d z‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm]; exact Complex.mul_conj _
  rw [T, mul_assoc _ (eval4 a b c d z), P] at J; dsimp only [eval4] at J ⊢; exact_mod_cast J

private lemma realU {A : Type*} [NormedField A] [Algebra ℚ A] (z : A) (H : poly z = 0)
    (w : Oˣ) : 0 < ‖(evalUnit z H w).val‖ :=
  norm_pos_iff.mpr (Units.ne_zero _)

private lemma normint {r s : ℝ} (R : poly r = 0) (S : poly s = 0) (ne : r ≠ s)
    (pos : 0 < tc r s - (rc r s) ^ 2) (w : Oˣ) :
    ∃ n : ℤ,
      (n : ℝ) =
        (evalUnit r R w).val * (evalUnit s S w).val *
          ‖(evalUnit (zc r s) (cnroot R S ne pos) w).val‖ ^ 2 :=
  by
  obtain ⟨a, b, c, d, H⟩ := coords w.val; use norm4 a b c d;
  change
    _ =
      emb r R w.val.val * emb s S w.val.val *
        ‖emb (zc r s) (cnroot R S ne pos) w.val.val‖ ^ 2;
  rw [H, evcoords, evcoords, evcoords]; exact normFactor R S ne pos ..

private lemma nprod {r s : ℝ} (R : poly r = 0) (S : poly s = 0) (ne : r ≠ s)
    (pos : 0 < tc r s - (rc r s) ^ 2) (w : Oˣ) :
    ‖(evalUnit r R w).val‖ * ‖(evalUnit s S w).val‖ *
        ‖(evalUnit (zc r s) (cnroot R S ne pos) w).val‖ ^ 2 =
      1 := by
  obtain ⟨a, A⟩ := normint R S ne pos w; obtain ⟨b, B⟩ := normint R S ne pos w⁻¹
  have W : a * b = 1 := by
    apply Int.cast_injective (α := ℝ); rw [Int.cast_mul, A, B];
    simp only [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_pow]; field_simp; norm_num
  have V := congrArg abs A;
  rw [abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ‖(evalUnit (zc r s) (cnroot R S ne pos) w).val‖)] at V;
  rcases Int.eq_one_or_neg_one_of_mul_eq_one W with h | h <;>
    simpa only [h, Int.cast_one, Int.cast_neg, abs_neg, abs_one, Real.norm_eq_abs] using
      V.symm

private lemma logsum {r s : ℝ} (R : poly r = 0) (S : poly s = 0) (ne : r ≠ s)
    (pos : 0 < tc r s - (rc r s) ^ 2) (w : Oˣ) :
    logs r R w + logs s S w + 2 * logs (zc r s) (cnroot R S ne pos) w = 0 := by
  have a := realU r R w; have b := realU s S w; have c := realU (zc r s) (cnroot R S ne pos) w
  have E := congrArg Real.log (nprod R S ne pos w);
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one] at E;
  simpa only [logs, Nat.cast_ofNat] using E

private lemma logcap {A B Z a b L M T : ℝ} (AP : 0 < A) (BP : 0 < B) (ZP : 0 < Z) (L0 : 0 < L)
    (M0 : 0 < M) (T0 : 0 < T) (lo : L⁻¹ ≤ A) (hi : A ≤ L) (lo' : M⁻¹ ≤ B) (hi' : B ≤ M)
    (bound : L * M ≤ T ^ 2) (a0 : |a| ≤ 1 / 2) (b0 : |b| ≤ 1 / 2)
    (eq : Real.log Z = a * Real.log A + b * Real.log B) : Z ≤ T := by
  have abslog {x m : ℝ} (X : 0 < x) (M : 0 < m) (H : m⁻¹ ≤ x) (I : x ≤ m) :
    |Real.log x| ≤ Real.log m := by
    rw [abs_le]; constructor
    · rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr M) H
    · exact Real.log_le_log X I
  have l := abslog AP L0 lo hi; have m := abslog BP M0 lo' hi';
  have t := Real.log_le_log (mul_pos L0 M0) bound;
  rw [Real.log_mul L0.ne' M0.ne', Real.log_pow] at t; apply (Real.log_le_log_iff ZP T0).mp;
  rw [eq]; have u := le_abs_self (a * Real.log A); have v := le_abs_self (b * Real.log B);
  rw [abs_mul] at u v; norm_num only [Nat.cast_ofNat] at t;
  linarith only [t, u, v, mul_le_mul a0 l (abs_nonneg _) (by norm_num),
    mul_le_mul b0 m (abs_nonneg _) (by norm_num)]

private lemma solve2 {a b c d x y : ℝ} (h : a * d - b * c ≠ 0) :
    let p := (x * d - y * b) / (a * d - b * c);
    let q := (a * y - c * x) / (a * d - b * c);
    p * a + q * b = x ∧ p * c + q * d = y :=
  by
  dsimp only;
  constructor <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;>
    ring

private lemma zbound {x y z l m L M T : ℝ} (P : x * y * z ^ 2 = 1) (U : l ≤ x) (V : m ≤ y)
    (U' : x ≤ L) (V' : y ≤ M) (l0 : 0 < l) (m0 : 0 < m) (tl : 1 ≤ l * m * T ^ 2)
    (tu : L * M ≤ 1) (t0 : 1 ≤ T) (z0 : 0 ≤ z) : T⁻¹ ≤ z ∧ z ≤ T := by
  have B := mul_le_mul U V m0.le (l0.le.trans U);
  have C := mul_le_mul U' V' (m0.le.trans V) (l0.le.trans (U.trans U')); constructor
  · have H : 1 ≤ z := by
      nlinarith only [P, mul_le_mul_of_nonneg_right (C.trans tu) (sq_nonneg z), z0,
        sq_nonneg (z - 1)]
    exact (inv_le_one_of_one_le₀ t0).trans H
  · by_contra! N;
    have Q : T ^ 2 < z ^ 2 := by nlinarith [mul_pos (sub_pos.mpr N) (by linarith : 0 < z + T)]
    nlinarith only [P, tl, mul_le_mul_of_nonneg_right B (sq_nonneg z),
      mul_lt_mul_of_pos_left Q (mul_pos l0 m0)]

private lemma balanced {r s : ℝ} (R : poly r = 0) (S : poly s = 0) (ra : rl ≤ r ∧ r ≤ rh)
    (sa : sl ≤ s ∧ s ≤ sh) (w : Oˣ) :
    ∃ (i j : ℤ) (P : 0 < tc r s - (rc r s) ^ 2) (ne : r ≠ s),
      let y := w * U ^ (-i) * V ^ (-j);
      ‖(evalUnit r R y).val‖ ≤ 13 ∧
        ‖(evalUnit s S y).val‖ ≤ 23 ∧ ‖(evalUnit (zc r s) (cnroot R S ne P) y).val‖ ≤ 4 := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, ur1, ur2, vr1, vr2, us1, us2, vs1, vs2⟩ :=
    archData ra sa
  have ne : r ≠ s := by dsimp [rl, rh, sl, sh] at *; linarith [ra.2, sa.1]
  let z := zc r s; let Z := cnroot R S ne P; let a := logs r R U; let b := logs r R V;
  let c := logs s S U; let d := logs s S V
  have au : 30 ≤ ‖(evalUnit r R U).val‖ ∧ ‖(evalUnit r R U).val‖ ≤ 31 := by
    rw [evalU, Real.norm_eq_abs, abs_of_nonpos (show U0 r ≤ 0 by dsimp [U0]; linarith)];
    dsimp [U0]; constructor <;> linarith
  have av : 1 / 5 ≤ ‖(evalUnit r R V).val‖ ∧ ‖(evalUnit r R V).val‖ ≤ 21 / 100 := by
    rw [evalV, Real.norm_eq_abs, abs_of_pos (show 0 < V0 r by dsimp [V0]; linarith)];
    exact ⟨vr1, vr2⟩
  have bu : 1 / 43 ≤ ‖(evalUnit s S U).val‖ ∧ ‖(evalUnit s S U).val‖ ≤ 24 / 1000 := by
    rw [evalU, Real.norm_eq_abs, abs_of_pos (show 0 < U0 s by dsimp [U0]; linarith)];
    exact ⟨us1, us2⟩
  have bv : 1 / (121 / 10) ≤ ‖(evalUnit s S V).val‖ ∧ ‖(evalUnit s S V).val‖ ≤ 84 / 1000 := by
    rw [evalV, Real.norm_eq_abs, abs_of_nonpos (show V0 s ≤ 0 by dsimp [V0]; linarith)];
    dsimp [V0]; constructor <;> linarith
  have A : 0 < a := Real.log_pos (by linarith [au.1]);
  have B : b < 0 := Real.log_neg (realU ..) (by linarith [av.2]);
  have C : c < 0 := Real.log_neg (realU ..) (by linarith [bu.2]);
  have D : d < 0 := Real.log_neg (realU ..) (by linarith [bv.2]);
  have det : a * d - b * c ≠ 0 := by
    nlinarith [mul_neg_of_pos_of_neg A D, mul_pos_of_neg_of_neg B C]
  let p := (logs r R w * d - logs s S w * b) / (a * d - b * c);
  let q := (a * logs s S w - c * logs r R w) / (a * d - b * c)
  obtain ⟨F, G⟩ := solve2 (x := logs r R w) (y := logs s S w) det;
  change p * a + q * b = _ at F; change p * c + q * d = _ at G
  let i := round p; let j := round q; let y := w * U ^ (-i) * V ^ (-j); let h := p - i;
  let k := q - j
  have E (x : ℝ) (X : poly x = 0) :
    logs x X y = logs x X w - (i : ℝ) * logs x X U - (j : ℝ) * logs x X V := by
    dsimp only [y]; rw [lm, lm, lp, lp]; push_cast; ring
  have R1 : logs r R y = h * logs r R U + k * logs r R V := by
    rw [E, ← F];
    dsimp [h, k, a, b]; ring
  have S1 : logs s S y = h * logs s S U + k * logs s S V := by
    rw [E, ← G];
    dsimp [h, k, c, d]; ring
  have Z1 : logs z Z y = h * logs z Z U + k * logs z Z V := by
    linear_combination
      (logsum R S ne P y) / 2 - R1 / 2 - S1 / 2 - h / 2 * (logsum R S ne P U) -
        k / 2 * (logsum R S ne P V)
  have zcap (v : Oˣ) (l m L M T : ℝ) (U : l ≤ ‖(evalUnit r R v).val‖)
    (V : m ≤ ‖(evalUnit s S v).val‖) (U' : ‖(evalUnit r R v).val‖ ≤ L)
    (V' : ‖(evalUnit s S v).val‖ ≤ M) (l0 : 0 < l) (m0 : 0 < m) (tl : 1 ≤ l * m * T ^ 2)
    (tu : L * M ≤ 1) (t0 : 1 ≤ T) :
    T⁻¹ ≤ ‖(evalUnit z Z v).val‖ ∧ ‖(evalUnit z Z v).val‖ ≤ T := by
    exact zbound (nprod R S ne P v) U V U' V' l0 m0 tl tu t0 (norm_nonneg _)
  have UZ :=
    zcap U 30 (1 / 43) 31 (24 / 1000) (6 / 5) au.1 bu.1 au.2 bu.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have VZ :=
    zcap V (1 / 5) (1 / (121 / 10)) (21 / 100) (84 / 1000) 8 av.1 bv.1 av.2 bv.2 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  use i, j, P, ne;
  refine
    ⟨logcap (realU ..) (realU ..) (realU ..) (L := 31) (M := 5) (by norm_num) (by norm_num)
        (by norm_num) (by linarith [au.1]) au.2 (by simpa only [one_div] using av.1)
        (by linarith [av.2]) (by norm_num) (abs_sub_round p) (abs_sub_round q) R1,
      ?_, ?_⟩
  · apply
      logcap (realU ..) (realU ..) (realU ..) (L := 43) (M := 121 / 10) (by norm_num)
        (by norm_num) (by norm_num) _ _ _ _ (by norm_num) (abs_sub_round p) (abs_sub_round q)
        S1
    · simpa only [one_div] using bu.1
    · linarith only [bu.2]
    · simpa only [one_div] using bv.1
    · linarith only [bv.2]
  · exact
      logcap (realU ..) (realU ..) (realU ..) (by norm_num) (by norm_num) (by norm_num) UZ.1
        UZ.2 VZ.1 VZ.2 (by norm_num) (abs_sub_round p) (abs_sub_round q) Z1

private lemma boxLift (a b c d : ℤ) (r s : ℝ) (ra : rl ≤ r ∧ r ≤ rh) (sa : sl ≤ s ∧ s ≤ sh)
    (R : |eval4 a b c d r| ≤ 13) (S : |eval4 a b c d s| ≤ 23)
    (Z : ‖eval4 a b c d (zc r s)‖ ≤ 4) :
    |a| ≤ 12 ∧ |b| ≤ 5 ∧ |c| ≤ 5 ∧ |d| ≤ 3 ∧ screen a b c d := by
  obtain ⟨_, r1, r2, r3, s1, s2, s3, x1, x2, x3, y1, y2, y3, _⟩ := archData ra sa
  let h := |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| + |(d : ℝ)|
  have re := (Complex.abs_re_le_norm (eval4 a b c d (zc r s))).trans Z;
  have im := (Complex.abs_im_le_norm (eval4 a b c d (zc r s))).trans Z
  dsimp only [eval4, zc] at re im;
  simp only [pow_succ, Complex.add_re, Complex.mul_re, Complex.add_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, zero_add, add_zero] at re im
  let w0 : ℝ := (1000) * (a : ℝ) + (-2195) * (b : ℝ) + (4819) * (c : ℝ) + (-10579) * (d : ℝ)
  have h0 : |w0| ≤ 13000 + h := by
    have l : |(a : ℝ) * (1) + (b : ℝ) * (r) + (c : ℝ) * (r ^ 2) + (d : ℝ) * (r ^ 3)| ≤ 13 :=
      by simpa [eval4] using R
    have m :
      |1000 * ((a : ℝ) * (1) + (b : ℝ) * (r) + (c : ℝ) * (r ^ 2) + (d : ℝ) * (r ^ 3))| ≤
        13000 :=
      by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]; linarith
    have B1 : |(b : ℝ) * (1000 * (r) - (-2195))| ≤ |(b : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) r1
    have B2 : |(c : ℝ) * (1000 * (r ^ 2) - (4819))| ≤ |(c : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) r2
    have B3 : |(d : ℝ) * (1000 * (r ^ 3) - (-10579))| ≤ |(d : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) r3
    have le (x y z t : ℝ) : |x - y - z - t| ≤ |x| + |y| + |z| + |t| := by
      calc
        _ ≤ |x - y - z| + |t| := abs_sub ..
        _ ≤ _ := by linarith [abs_sub x y, abs_sub (x - y) z]
    have eq :
      w0 =
        1000 * ((a : ℝ) * (1) + (b : ℝ) * (r) + (c : ℝ) * (r ^ 2) + (d : ℝ) * (r ^ 3)) -
              ((b : ℝ) * (1000 * (r) - (-2195))) -
            ((c : ℝ) * (1000 * (r ^ 2) - (4819))) -
          ((d : ℝ) * (1000 * (r ^ 3) - (-10579))) :=
      by dsimp [w0]; ring
    rw [eq]; dsimp only [h];
    linarith [le
        (1000 * ((a : ℝ) * (1) + (b : ℝ) * (r) + (c : ℝ) * (r ^ 2) + (d : ℝ) * (r ^ 3)))
        ((b : ℝ) * (1000 * (r) - (-2195))) ((c : ℝ) * (1000 * (r ^ 2) - (4819)))
        ((d : ℝ) * (1000 * (r ^ 3) - (-10579))),
      abs_nonneg (a : ℝ)]
  let w1 : ℝ := (1000) * (a : ℝ) + (1656) * (b : ℝ) + (2741) * (c : ℝ) + (4539) * (d : ℝ)
  have h1 : |w1| ≤ 23000 + h := by
    have l : |(a : ℝ) * (1) + (b : ℝ) * (s) + (c : ℝ) * (s ^ 2) + (d : ℝ) * (s ^ 3)| ≤ 23 :=
      by simpa [eval4] using S
    have m :
      |1000 * ((a : ℝ) * (1) + (b : ℝ) * (s) + (c : ℝ) * (s ^ 2) + (d : ℝ) * (s ^ 3))| ≤
        23000 :=
      by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]; linarith
    have B1 : |(b : ℝ) * (1000 * (s) - (1656))| ≤ |(b : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) s1
    have B2 : |(c : ℝ) * (1000 * (s ^ 2) - (2741))| ≤ |(c : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) s2
    have B3 : |(d : ℝ) * (1000 * (s ^ 3) - (4539))| ≤ |(d : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) s3
    have le (x y z t : ℝ) : |x - y - z - t| ≤ |x| + |y| + |z| + |t| := by
      calc
        _ ≤ |x - y - z| + |t| := abs_sub ..
        _ ≤ _ := by linarith [abs_sub x y, abs_sub (x - y) z]
    have eq :
      w1 =
        1000 * ((a : ℝ) * (1) + (b : ℝ) * (s) + (c : ℝ) * (s ^ 2) + (d : ℝ) * (s ^ 3)) -
              ((b : ℝ) * (1000 * (s) - (1656))) -
            ((c : ℝ) * (1000 * (s ^ 2) - (2741))) -
          ((d : ℝ) * (1000 * (s ^ 3) - (4539))) :=
      by dsimp [w1]; ring
    rw [eq]; dsimp only [h];
    linarith [le
        (1000 * ((a : ℝ) * (1) + (b : ℝ) * (s) + (c : ℝ) * (s ^ 2) + (d : ℝ) * (s ^ 3)))
        ((b : ℝ) * (1000 * (s) - (1656))) ((c : ℝ) * (1000 * (s ^ 2) - (2741)))
        ((d : ℝ) * (1000 * (s ^ 3) - (4539))),
      abs_nonneg (a : ℝ)]
  let w2 : ℝ := (1000) * (a : ℝ) + (270) * (b : ℝ) + (-1780) * (c : ℝ) + (-1480) * (d : ℝ)
  have h2 : |w2| ≤ 4000 + h := by
    have l :
      |(a : ℝ) * (1) + (b : ℝ) * (rc r s) + (c : ℝ) * ((rc r s) ^ 2 - (ic r s) ^ 2) +
            (d : ℝ) * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2)| ≤
        4 :=
      by convert re using 2; norm_num; ring
    have m :
      |1000 *
            ((a : ℝ) * (1) + (b : ℝ) * (rc r s) + (c : ℝ) * ((rc r s) ^ 2 - (ic r s) ^ 2) +
              (d : ℝ) * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2))| ≤
        4000 :=
      by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]; linarith
    have B1 : |(b : ℝ) * (1000 * (rc r s) - (270))| ≤ |(b : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) x1
    have B2 : |(c : ℝ) * (1000 * ((rc r s) ^ 2 - (ic r s) ^ 2) - (-1780))| ≤ |(c : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) x2
    have B3 :
      |(d : ℝ) * (1000 * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2) - (-1480))| ≤ |(d : ℝ)| :=
      by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) x3
    have le (x y z t : ℝ) : |x - y - z - t| ≤ |x| + |y| + |z| + |t| := by
      calc
        _ ≤ |x - y - z| + |t| := abs_sub ..
        _ ≤ _ := by linarith [abs_sub x y, abs_sub (x - y) z]
    have eq :
      w2 =
        1000 *
                ((a : ℝ) * (1) + (b : ℝ) * (rc r s) +
                    (c : ℝ) * ((rc r s) ^ 2 - (ic r s) ^ 2) +
                  (d : ℝ) * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2)) -
              ((b : ℝ) * (1000 * (rc r s) - (270))) -
            ((c : ℝ) * (1000 * ((rc r s) ^ 2 - (ic r s) ^ 2) - (-1780))) -
          ((d : ℝ) * (1000 * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2) - (-1480))) :=
      by dsimp [w2]; ring
    rw [eq]; dsimp only [h];
    linarith [le
        (1000 *
          ((a : ℝ) * (1) + (b : ℝ) * (rc r s) + (c : ℝ) * ((rc r s) ^ 2 - (ic r s) ^ 2) +
            (d : ℝ) * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2)))
        ((b : ℝ) * (1000 * (rc r s) - (270)))
        ((c : ℝ) * (1000 * ((rc r s) ^ 2 - (ic r s) ^ 2) - (-1780)))
        ((d : ℝ) * (1000 * ((rc r s) ^ 3 - 3 * rc r s * (ic r s) ^ 2) - (-1480))),
      abs_nonneg (a : ℝ)]
  let w3 : ℝ := (0) * (a : ℝ) + (1361) * (b : ℝ) + (734) * (c : ℝ) + (-2225) * (d : ℝ)
  have h3 : |w3| ≤ 4000 + h := by
    have l :
      |(a : ℝ) * (0) + (b : ℝ) * (ic r s) + (c : ℝ) * (2 * rc r s * ic r s) +
            (d : ℝ) * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3)| ≤
        4 :=
      by convert im using 2; norm_num; ring
    have m :
      |1000 *
            ((a : ℝ) * (0) + (b : ℝ) * (ic r s) + (c : ℝ) * (2 * rc r s * ic r s) +
              (d : ℝ) * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3))| ≤
        4000 :=
      by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000)]; linarith
    have B1 : |(b : ℝ) * (1000 * (ic r s) - (1361))| ≤ |(b : ℝ)| := by
      rw [abs_mul];
      exact mul_le_of_le_one_right (abs_nonneg _) y1
    have B2 : |(c : ℝ) * (1000 * (2 * rc r s * ic r s) - (734))| ≤ |(c : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) y2
    have B3 :
      |(d : ℝ) * (1000 * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3) - (-2225))| ≤ |(d : ℝ)| :=
      by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) y3
    have le (x y z t : ℝ) : |x - y - z - t| ≤ |x| + |y| + |z| + |t| := by
      calc
        _ ≤ |x - y - z| + |t| := abs_sub ..
        _ ≤ _ := by linarith [abs_sub x y, abs_sub (x - y) z]
    have eq :
      w3 =
        1000 *
                ((a : ℝ) * (0) + (b : ℝ) * (ic r s) + (c : ℝ) * (2 * rc r s * ic r s) +
                  (d : ℝ) * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3)) -
              ((b : ℝ) * (1000 * (ic r s) - (1361))) -
            ((c : ℝ) * (1000 * (2 * rc r s * ic r s) - (734))) -
          ((d : ℝ) * (1000 * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3) - (-2225))) :=
      by dsimp [w3]; ring
    rw [eq]; dsimp only [h];
    linarith [le
        (1000 *
          ((a : ℝ) * (0) + (b : ℝ) * (ic r s) + (c : ℝ) * (2 * rc r s * ic r s) +
            (d : ℝ) * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3)))
        ((b : ℝ) * (1000 * (ic r s) - (1361)))
        ((c : ℝ) * (1000 * (2 * rc r s * ic r s) - (734)))
        ((d : ℝ) * (1000 * (3 * (rc r s) ^ 2 * ic r s - (ic r s) ^ 3) - (-2225))),
      abs_nonneg (a : ℝ)]
  have L0 : 156824883149000 * |(a : ℝ)| ≤ 1832982513216000 + 204724295889 * h := by
    have eq :
      156824883149000 * (a : ℝ) =
        (16378677830) * w0 + (45614591010) * w1 + (94831614309) * w2 + (-47899412740) * w3 :=
      by dsimp [w0, w1, w2, w3]; ring
    have H := congrArg abs eq;
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 156824883149000)] at H; rw [H];
    calc
      _ ≤
          |(16378677830 : ℝ) * w0| + |(45614591010 : ℝ) * w1| + |(94831614309 : ℝ) * w2| +
            |(-47899412740 : ℝ) * w3| := by
        linarith [abs_add_le ((16378677830) * w0 + (45614591010) * w1 + (94831614309) * w2)
            ((-47899412740) * w3),
          abs_add_le ((16378677830) * w0 + (45614591010) * w1) ((94831614309) * w2),
          abs_add_le ((16378677830) * w0) ((45614591010) * w1)]
      _ ≤ _ := by simp only [abs_mul]; norm_num; linarith
  have L1 : 156824883149000 * |(b : ℝ)| ≤ 721613818000000 + 109810302000 * h := by
    have eq :
      156824883149000 * (b : ℝ) =
        (-14477171000) * w0 + (8004109000) * w1 + (6473062000) * w2 + (80855960000) * w3 :=
      by dsimp [w0, w1, w2, w3]; ring
    have H := congrArg abs eq;
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 156824883149000)] at H; rw [H];
    calc
      _ ≤
          |(-14477171000 : ℝ) * w0| + |(8004109000 : ℝ) * w1| + |(6473062000 : ℝ) * w2| +
            |(80855960000 : ℝ) * w3| := by
        linarith [abs_add_le ((-14477171000) * w0 + (8004109000) * w1 + (6473062000) * w2)
            ((80855960000) * w3),
          abs_add_le ((-14477171000) * w0 + (8004109000) * w1) ((6473062000) * w2),
          abs_add_le ((-14477171000) * w0) ((8004109000) * w1)]
      _ ≤ _ := by simp only [abs_mul]; norm_num; linarith
  have L2 : 156824883149000 * |(c : ℝ)| ≤ 683035365000000 + 60513767000 * h := by
    have eq :
      156824883149000 * (c : ℝ) =
        (11275709000) * w0 + (17868364000) * w1 + (-29144073000) * w2 + (2225621000) * w3 :=
      by dsimp [w0, w1, w2, w3]; ring
    have H := congrArg abs eq;
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 156824883149000)] at H; rw [H];
    calc
      _ ≤
          |(11275709000 : ℝ) * w0| + |(17868364000 : ℝ) * w1| + |(-29144073000 : ℝ) * w2| +
            |(2225621000 : ℝ) * w3| := by
        linarith [abs_add_le ((11275709000) * w0 + (17868364000) * w1 + (-29144073000) * w2)
            ((2225621000) * w3),
          abs_add_le ((11275709000) * w0 + (17868364000) * w1) ((-29144073000) * w2),
          abs_add_le ((11275709000) * w0) ((17868364000) * w1)]
      _ ≤ _ := by simp only [abs_mul]; norm_num; linarith
  have L3 : 156824883149000 * |(d : ℝ)| ≤ 418728552000000 + 41871577000 * h := by
    have eq :
      156824883149000 * (d : ℝ) =
        (-5135757000) * w0 + (10790549000) * w1 + (-5654792000) * w2 + (-20290479000) * w3 :=
      by dsimp [w0, w1, w2, w3]; ring
    have H := congrArg abs eq;
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 156824883149000)] at H; rw [H];
    calc
      _ ≤
          |(-5135757000 : ℝ) * w0| + |(10790549000 : ℝ) * w1| + |(-5654792000 : ℝ) * w2| +
            |(-20290479000 : ℝ) * w3| := by
        linarith [abs_add_le ((-5135757000) * w0 + (10790549000) * w1 + (-5654792000) * w2)
            ((-20290479000) * w3),
          abs_add_le ((-5135757000) * w0 + (10790549000) * w1) ((-5654792000) * w2),
          abs_add_le ((-5135757000) * w0) ((10790549000) * w1)]
      _ ≤ _ := by simp only [abs_mul]; norm_num; linarith
  have H : h ≤ 25 := by dsimp only [h] at *; linarith only [L0, L1, L2, L3]
  have W0 : |(a : ℝ)| ≤ 12 := by linarith only [L0, H]
  have W1 : |(b : ℝ)| ≤ 5 := by linarith only [L1, H]
  have W2 : |(c : ℝ)| ≤ 5 := by linarith only [L2, H]
  have W3 : |(d : ℝ)| ≤ 3 := by linarith only [L3, H]
  refine
    ⟨by exact_mod_cast W0, by exact_mod_cast W1, by exact_mod_cast W2, by exact_mod_cast W3,
      ?_⟩
  dsimp only [screen]; refine ⟨?_, ?_, ?_, ?_⟩
  · have Z : |w0| ≤ 13025 := by linarith only [h0, H]
    have C : (((1000 * a - 2195 * b + 4819 * c - 10579 * d : ℤ) : ℝ)) = w0 := by
      dsimp [w0];
      push_cast; ring
    rw [← C] at Z; exact_mod_cast Z
  · have Z : |w1| ≤ 23025 := by linarith only [h1, H]
    have C : (((1000 * a + 1656 * b + 2741 * c + 4539 * d : ℤ) : ℝ)) = w1 := by
      dsimp [w1];
      push_cast; ring
    rw [← C] at Z; exact_mod_cast Z
  · have Z : |w2| ≤ 4025 := by linarith only [h2, H]
    have C : (((1000 * a + 270 * b - 1780 * c - 1480 * d : ℤ) : ℝ)) = w2 := by
      dsimp [w2];
      push_cast; ring
    rw [← C] at Z; exact_mod_cast Z
  · have Z : |w3| ≤ 4025 := by linarith only [h3, H]
    have C : (((1361 * b + 734 * c - 2225 * d : ℤ) : ℝ)) = w3 := by
      dsimp [w3]; push_cast;
      ring
    rw [← C] at Z; exact_mod_cast Z

private def flag (b : Bool) : Oˣ :=
  if b then -1 else 1

private def expWord (b : Bool × ℤ × ℤ) : Oˣ :=
  flag b.1 * U ^ b.2.1 * V ^ b.2.2

private lemma wordlog {x : ℝ} (X : poly x = 0) (b : Bool × ℤ × ℤ) :
    logs x X (expWord b) = b.2.1 * logs x X U + b.2.2 * logs x X V := by
  rw [expWord, lm, lm, lp, lp];
  have F : logs x X (flag b.1) = 0 := by
    cases h : b.1 <;> simp [flag, logs, evalUnit]
  rw [F, zero_add]

private lemma wordinj : Function.Injective expWord := by
  obtain ⟨r, s, rl, rh, sl, sh, R, S⟩ := roots;
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ur, ur', vr, vr', us, us', vs, vs'⟩ :=
    archData ⟨rl, rh⟩ ⟨sl, sh⟩
  let a := logs r R U; let b := logs r R V; let c := logs s S U; let d := logs s S V
  have A : 0 < a := by
    apply Real.log_pos; rw [evalU, Real.norm_eq_abs]; dsimp [U0];
    rw [abs_of_nonpos (by linarith)]; linarith
  have B : b < 0 := by
    apply Real.log_neg (realU ..); rw [evalV, Real.norm_eq_abs, abs_lt];
    dsimp [V0]; constructor <;> linarith
  have C : c < 0 := by
    apply Real.log_neg (realU ..); rw [evalU, Real.norm_eq_abs, abs_lt];
    dsimp [U0]; constructor <;> linarith
  have D : d < 0 := by
    apply Real.log_neg (realU ..); rw [evalV, Real.norm_eq_abs, abs_lt];
    dsimp [V0]; constructor <;> linarith
  have delta : a * d - b * c ≠ 0 := by
    nlinarith [mul_neg_of_pos_of_neg A D, mul_pos_of_neg_of_neg B C]
  rintro ⟨x, i, j⟩ ⟨y, k, l⟩ H; have h := congrArg (logs r R) H;
  have t := congrArg (logs s S) H; rw [wordlog, wordlog] at h t;
  change (i : ℝ) * a + j * b = k * a + l * b at h;
  change (i : ℝ) * c + j * d = k * c + l * d at t
  have I : i = k := by
    apply Int.cast_injective (α := ℝ);
    apply mul_right_cancel₀ (b := a * d - b * c) delta; linear_combination d * h - b * t
  have J : j = l := by
    apply Int.cast_injective (α := ℝ);
    apply mul_right_cancel₀ (b := a * d - b * c) delta; linear_combination a * t - c * h
  subst k; subst l; have F : flag x = flag y := mul_right_cancel (mul_right_cancel H);
  have ne : (-1 : Oˣ) ≠ 1 := by
    intro E; have J := congrArg (fun z : Oˣ ↦ z.val.val) E;
    change (-1 : K) = 1 at J; norm_num at J
  cases x <;> cases y <;> simp_all [flag]

private lemma wordsur : Function.Surjective expWord := by
  obtain ⟨r, s, L, H, L', H', R, S⟩ := roots; intro w;
  obtain ⟨i, j, P, ne, A, B, C⟩ := balanced R S ⟨L, H⟩ ⟨L', H'⟩ w;
  let y := w * U ^ (-i) * V ^ (-j); obtain ⟨a, b, c, d, E⟩ := coords y.val;
  let Z := cnroot R S ne P
  have ev {A : Type} [Field A] [Algebra ℚ A] (z : A) (J : poly z = 0) :
    (evalUnit z J y).val = eval4 a b c d z := by
    change emb z J y.val.val = _;
    rw [E, evcoords]
  change ‖(evalUnit r R y).val‖ ≤ 13 at A; change ‖(evalUnit s S y).val‖ ≤ 23 at B;
  change ‖(evalUnit (zc r s) Z y).val‖ ≤ 4 at C; rw [ev r R, Real.norm_eq_abs] at A;
  rw [ev s S, Real.norm_eq_abs] at B; rw [ev (zc r s) Z] at C
  have T := nprod R S ne P y; rw [ev r R, ev s S, ev (zc r s) Z] at T;
  have N : |norm4 a b c d| = 1 := by
    apply Int.cast_injective (α := ℝ); push_cast;
    rw [normFactor R S ne P, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg ‖eval4 a b c d (zc r s)‖)];
    simpa [Real.norm_eq_abs] using T
  obtain ⟨A, B, C, D, F⟩ := boxLift a b c d r s ⟨L, H⟩ ⟨L', H'⟩ A B C
  have iso : w = y * U ^ i * V ^ j := by
    dsimp only [y];
    rw [show
        w * U ^ (-i) * V ^ (-j) * U ^ i * V ^ j = w * (U ^ (-i) * U ^ i) * (V ^ (-j) * V ^ j)
        by ac_rfl];
    simp
  have invV : (V⁻¹).val.val = -(3 + t + t ^ 2 + t ^ 3) := rfl
  rcases filterBox A B C D F N with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have B : y = 1 := Units.ext (Subtype.ext (by simpa [eval4] using E)); use (false, i, j);
    rw [iso, B]; rfl
  · have B : y = -1 := Units.ext (Subtype.ext (by simpa [eval4] using E)); use (true, i, j);
    rw [iso, B]; rfl
  · have B : y = -(V⁻¹) := by
      apply Units.ext; apply Subtype.ext;
      change y.val.val = -((V⁻¹).val.val); rw [invV, E]; simp [eval4]
    use (true, i, j - 1); rw [iso, B];
    change (-1 : Oˣ) * U ^ i * V ^ (j - 1) = -(V⁻¹) * U ^ i * V ^ j; rw [_root_.zpow_sub_one];
    simp only [neg_mul]; congr 1;
    simp only [mul_left_comm, mul_comm, mul_one]
  · have B : y = V⁻¹ := by
      apply Units.ext; apply Subtype.ext; rw [invV, E];
      simp only [eval4, Int.cast_neg, Int.cast_one, Int.cast_ofNat]; ring
    use (false, i, j - 1); rw [iso, B];
    change (1 : Oˣ) * U ^ i * V ^ (j - 1) = V⁻¹ * U ^ i * V ^ j;
    rw [_root_.zpow_sub_one, one_mul]; simp only [mul_left_comm, mul_comm]

end
end Quartic98443
open Quartic98443 Polynomial

/-- **All units in the quartic field of discriminant −98443.**

Let $K=\mathbb Q[\theta]$ with $\theta^4-2\theta^2+3\theta-7=0$. Its full ring of integers
is $\mathbb Z[\theta]$. Every unit has a unique expression $\pm u^a v^b$ with $a,b$ integers,
where $u=\theta^3-2\theta^2+3\theta-4$ and $v=\theta^3-4\theta+2$. Both generators have
norm minus one. The proof rounds in the real logarithm plane and bounds the resulting
unit in four integer coordinates. An exact check of 21,175 possibilities finishes the
argument without a zeta-function estimate or the generalized Riemann hypothesis.

Source: P. Stevenhagen, [The arithmetic of number rings](https://library.slmath.org/books/Book44/files/08psh.pdf#page=41),
MSRI Publications 44 (2008), Example 12.4, pp. 249–253. The two proposed units come from
the example; the unconditional proof that they generate is derived here. -/
public theorem unit_generators_of_the_quartic_of_discriminant_minus98443 :
    let f : ℚ[X] := X ^ 4 - 2 * X ^ 2 + 3 * X - 7;
    let K := AdjoinRoot f;
    let t := AdjoinRoot.root f;
    let O := integralClosure ℤ K
    Irreducible f ∧
      Algebra.adjoin ℤ { t } = O ∧
        ∃ u v : Oˣ,
          u.val.val = t ^ 3 - 2 * t ^ 2 + 3 * t - 4 ∧
            v.val.val = t ^ 3 - 4 * t + 2 ∧
              Algebra.norm ℚ u.val.val = -1 ∧
                Algebra.norm ℚ v.val.val = -1 ∧
                  Function.Bijective
                    (fun e : Bool × ℤ × ℤ ↦
                      (if e.1 then -1 else 1) * u ^ e.2.1 * v ^ e.2.2) := by
  refine ⟨irr, maximal, U, V, rfl, rfl, ?_, ?_, wordinj, wordsur⟩
  all_goals
    let e :=
      (AdjoinRoot.powerBasis mon.ne_zero).basis.reindex
        (finCongr (show (AdjoinRoot.powerBasis mon.ne_zero).dim = 4 from deg))
  all_goals
    have he (i : Fin 4) : e i = t ^ (i : ℕ) := by
      rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]; rfl
  all_goals
    have hc (j : Fin 4) :
      t * e j =
        (Quartic98443.comp 0 j) • e 0 + (Quartic98443.comp 1 j) • e 1 +
            (Quartic98443.comp 2 j) • e 2 +
          (Quartic98443.comp 3 j) • e 3 :=
      by
      simp only [he, Algebra.smul_def];
      fin_cases j <;> norm_num [Quartic98443.comp] <;>
        first
        | linear_combination eqt
        | ring
  all_goals
    have M : Algebra.leftMulMatrix e t = Quartic98443.comp := by
      ext i j;
      rw [Algebra.leftMulMatrix_eq_repr_mul, hc];
      fin_cases i <;> simp [Module.Basis.repr_self]
  · change Algebra.norm ℚ (t ^ 3 - 2 * t ^ 2 + 3 * t - 4) = _;
    rw [Algebra.norm_eq_matrix_det e];
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, M]; decide +kernel
  · change Algebra.norm ℚ (t ^ 3 - 4 * t + 2) = _; rw [Algebra.norm_eq_matrix_det e];
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, M]; decide +kernel

end MetaMathlibExt
