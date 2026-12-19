/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Odd eigenvalue digits of finite weight-zero Hecke sections
-/
namespace FiniteDyadicHeckeSections
open Finset Matrix Polynomial
private def entry (i j : ℕ) : ℕ :=
  if j ≤ 2 * i ∧ i ≤ 2 * j then
    3 * i * (i + j - 1).factorial * 2 ^ (2 * i + 2 * j - 1) /
      ((2 * i - j).factorial * (2 * j - i).factorial)
  else 0

private def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j => (entry (i + 1) (j + 1) : ℚ)

private abbrev Arr :=
  Array (Array ℚ)

private def get (v : Arr) (i j : ℕ) : ℚ :=
  (v[i]?.getD #[])[j]?.getD 0

private def build (n : ℕ) (f : ℕ → ℕ → ℚ) : Arr :=
  ((List.range n).map fun i => ((List.range n).map (f i)).toArray).toArray

private def decomp (n : ℕ) (t : ℕ) : Arr :=
  let v :=
    build n fun i j => (if i = j then (t : ℚ) else 0) - (entry (i + 1) (j + 1) : ℚ)
  (List.range n).foldl
    (fun b k =>
      build n fun i j =>
        if k < i ∧ k < j then get b i j - get b i k / get b k k * get b k j
        else if k < i ∧ j = k then get b i k / get b k k else get b i j)
    v

private def lo (n t : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if j < i then get (decomp n t) i j else if i = j then 1 else 0

private def up (n t : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
  if i ≤ j then get (decomp n t) i j else 0

private def poly {n : ℕ} (a : Fin (n + 1) → ℤ) : ℚ[X] :=
  ofFn (n + 1) fun i => (a i : ℚ)

private def value {n : ℕ} (a : Fin (n + 1) → ℤ) (x : ℚ) : ℚ :=
  ∑ i : Fin (n + 1), (a i : ℚ) * x ^ i.val

private lemma polynomial {n : ℕ} (a : Fin (n + 1) → ℤ)
    (h :
      ∀ t : Fin (n + 1),
        (∀ i j : Fin n,
            ∑ k : Fin n, lo n t i k * up n t k j =
              (if i = j then (t.val : ℚ) else 0) - M n i j) ∧
          ∏ i : Fin n, up n t i i = value a t) :
    (M n).charpoly = poly a := by
  apply sub_eq_zero.mp
  apply
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun t : Fin (n + 1) =>
      (t.val : ℚ)) (fun i j eq => Fin.ext (Nat.cast_injective eq))
  · intro t; rw [eval_sub, eval_charpoly, sub_eq_zero]
    have id : lo n t * up n t = scalar (Fin n) (t.val : ℚ) - M n := by
      ext i j
      change ∑ k : Fin n, _ = (diagonal (fun _ => (t.val : ℚ))) i j - M n i j
      simpa [diagonal_apply, eq_comm] using (h t).1 i j
    have dl : (lo n t).det = 1 := by
      rw [(lo n t).det_of_isLowerTriangular
          (by intro i j hij; change i < j at hij; simp [lo, not_lt.mpr hij.le, hij.ne])]
      simp [lo]
    have du : (up n t).det = ∏ i : Fin n, up n t i i :=
      (up n t).det_of_isUpperTriangular
        (by intro i j hij; change j < i at hij; simp [up, not_le.mpr hij])
    rw [← id, det_mul, dl, one_mul, du, (h t).2]; unfold poly value
    rw [ofFn_eq_sum_monomial, ← coe_evalRingHom, map_sum]
    simp only [coe_evalRingHom, eval_monomial]
  · rw [Fintype.card_fin]; apply Nat.lt_succ_of_le; apply (natDegree_sub_le ..).trans
    apply max_le
    · simp
    · exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)

private def a6 (i : Fin 7) : ℤ :=
  ![1207414189650115418917785969885184, -57991055050396786447096391663616,
      72250406413022890094372061184, -2134644672792152311332864, 1275399995924866048,
      -11828294808, 1]
    i

private lemma char6 : (M 6).charpoly = poly a6 := by
  apply polynomial; intro t
  fin_cases t <;> decide +kernel

private def a9 (i : Fin 10) : ℤ :=
  ![-987368228875237344240530022929208130937633367725295689569460415784550400,
      47615254897210977943548605194120662826702164458676233278415957615706112,
      -61075707539771523867333326154348793107471649619778763905998128152576,
      1998558256432205960482578315156038243023010758258678374726631424,
      -1556014999856811618292669128575808809226195993198015283200,
      26272662631112272706869499198557969661768784412672,
      -8451605978128184996478676475086601453568, 42888824767376078947211207680,
      -2548015672161432, 1]
    i

private lemma char9 : (M 9).charpoly = poly a9 := by
  apply polynomial; intro t
  fin_cases t <;> decide +kernel

private def a12 (i : Fin 13) : ℤ :=
  ![(5210409535387978916880661025390625 * 2 ^ 306),
      (-141665117087739725529777264670143619714265109375 * 2 ^ 257),
      (25847040096988107439258486239930936594536698413177539045625 * 2 ^ 210),
      (-120518652033509871689194959455379060510284202125527372365791131875 * 2 ^ 173),
      (880785378251341943542343420442951294431638247983578663202885517187909 * 2 ^ 140),
      (-38363391751448857954833813792723023846965928265466743586627607980182759 * 2 ^ 109),
      (9336984390311825956805248217888026796495561218921032902505889594935193 * 2 ^ 80),
      -105218783220968764201739052829839227433992967903457388119898712042672504749816807424,
      18076144964947448144550676298982639102617346901018965965720814824194048,
      -49399856657302997385916923707635257290545729457312759808,
      1745765072112780353745489728048761857024, -580326657624147063960, 1]
    i

private lemma char12 : (M 12).charpoly = poly a12 := by
  apply polynomial; intro t
  fin_cases t <;> decide +kernel

private instance instHeckeTwoPrime : Fact (Nat.Prime 2) :=
  ⟨by decide⟩

private noncomputable def ip {n : ℕ} (b : Fin (n + 1) → ℤ) : ℤ[X] :=
  ofFn (n + 1) b

private def evalI {n : ℕ} (b : Fin (n + 1) → ℤ) (t : ℤ) : ℤ :=
  ∑ i : Fin (n + 1), b i * t ^ i.val

private def evalD {n : ℕ} (b : Fin (n + 1) → ℤ) (t : ℤ) : ℤ :=
  ∑ i : Fin (n + 1), b i * i.val * t ^ (i.val - 1)

private lemma evals {n : ℕ} (b : Fin (n + 1) → ℤ) (t : ℤ) :
    (ip b).eval t = evalI b t ∧ (ip b).derivative.eval t = evalD b t := by
  unfold ip evalI evalD; rw [ofFn_eq_sum_monomial]; constructor
  · rw [eval_finsetSum]; simp only [eval_monomial]
  · rw [derivative_sum, eval_finsetSum]; simp only [derivative_monomial, eval_monomial]

private lemma hensel (P : ℤ[X]) (a : ℤ) (hv : (4096 : ℤ) ∣ P.eval a)
    (hd : ¬(2 : ℤ) ∣ P.derivative.eval a) :
    ∃ y : ℤ_[2], P.aeval y = 0 ∧ PadicInt.toZModPow 12 y = (a : ZMod (2 ^ 12)) := by
  have ca (f : ℤ[X]) : f.aeval (a : ℤ_[2]) = (f.eval a : ℤ) := by
    exact Polynomial.eval₂_at_apply (p := f) (Int.castRingHom ℤ_[2]) a
  have hd' : ‖P.derivative.aeval (a : ℤ_[2])‖ = 1 := by
    rw [ca]
    apply le_antisymm (PadicInt.norm_le_one _); apply le_of_not_gt
    exact fun h => hd ((PadicInt.norm_int_lt_one_iff_dvd _).mp h)
  have hv' : ‖P.aeval (a : ℤ_[2])‖ < ‖P.derivative.aeval (a : ℤ_[2])‖ ^ 2 := by
    rw [hd', one_pow, ca, PadicInt.norm_int_lt_one_iff_dvd]
    exact dvd_trans (by decide : (2 : ℤ) ∣ 4096) hv
  obtain ⟨y, hy, near, _, _⟩ := hensels_lemma hv'; refine ⟨y, hy, ?_⟩; rw [hd'] at near
  let h := y - a
  have hm : h ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    change ¬IsUnit h
    exact PadicInt.not_isUnit_iff.mpr near
  let k := P.derivative.aeval (a : ℤ_[2])
  have ku : IsUnit k := PadicInt.isUnit_iff.mpr hd'
  obtain ⟨q, hq⟩ := (P.map (algebraMap ℤ ℤ_[2])).binomExpansion (a : ℤ_[2]) h
  simp only [eval_map_algebraMap, derivative_map] at hq
  have addh : (a : ℤ_[2]) + h = y := by dsimp [h]; ring
  rw [addh, hy] at hq
  have qu : IsUnit (k + q * h) := by
    by_contra n
    apply (show k ∉ IsLocalRing.maximalIdeal ℤ_[2] from fun e => e ku)
    have z :=
      (IsLocalRing.maximalIdeal ℤ_[2]).sub_mem
        (show k + q * h ∈ IsLocalRing.maximalIdeal ℤ_[2] from n)
        ((IsLocalRing.maximalIdeal ℤ_[2]).mul_mem_left q hm)
    simpa using z
  have eq : h * (k + q * h) = -(P.aeval (a : ℤ_[2])) := by
    dsimp [k]
    linear_combination -hq
  have dv : (2 : ℤ_[2]) ^ 12 ∣ h := by
    rw [← qu.dvd_mul_right, eq, ca, dvd_neg]
    exact_mod_cast (map_dvd (Int.castRingHom ℤ_[2]) hv)
  have mem : h ∈ RingHom.ker (PadicInt.toZModPow 12) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact dv
  have e := RingHom.mem_ker.mp mem
  change PadicInt.toZModPow 12 (y - (a : ℤ_[2])) = 0 at e
  exact
    sub_eq_zero.mp
      (by simpa only [map_sub, map_intCast] using e :
        PadicInt.toZModPow 12 y - (a : ZMod (2 ^ 12)) = 0)

private def normalized {n : ℕ} (a : Fin (n + 1) → ℤ) (s v : ℕ) (i : Fin (n + 1)) : ℤ :=
  a i * 2 ^ (s * i.val) / 2 ^ v

private def check {n : ℕ} (a : Fin (n + 1) → ℤ) (s v r : ℕ) : Prop :=
  let b := normalized a s v
  (∀ i, a i * 2 ^ (s * i.val) = 2 ^ v * b i) ∧
    (4096 : ℤ) ∣ evalI b r ∧ ¬(2 : ℤ) ∣ evalD b r ∧ r % 2 = 1

private instance instNormalizedPolynomialTest {n : ℕ} (a : Fin (n + 1) → ℤ) (s v r : ℕ) :
    Decidable (check a s v r) := by unfold check; infer_instance

private lemma rootOfTest {n : ℕ} (a : Fin (n + 1) → ℤ) (s v r : ℕ)
    (ch : (M n).charpoly = poly a) (h : check a s v r) :
    ∃ y : ℤ_[2],
      PadicInt.toZModPow 12 y = (r : ZMod (2 ^ 12)) ∧
        Polynomial.aeval ((2 : ℚ_[2]) ^ s * (y : ℚ_[2])) (M n).charpoly = 0 := by
  let b := normalized a s v; obtain ⟨scale, ev, de, _⟩ := h
  obtain ⟨y, hy, hr⟩ :=
    hensel (ip b) r (by rw [(evals ..).1]; exact ev) (by rw [(evals ..).2]; exact de)
  refine ⟨y, by simpa using hr, ?_⟩
  have zero : ∑ i : Fin (n + 1), (b i : ℤ_[2]) * y ^ i.val = 0 := by
    simpa only [ip, ofFn_eq_sum_monomial, map_sum, aeval_monomial, Algebra.smul_def,
      eq_intCast] using hy
  have z : ∑ i : Fin (n + 1), (b i : ℚ_[2]) * (y : ℚ_[2]) ^ i.val = 0 := by
    have hz := congrArg PadicInt.Coe.ringHom zero
    simpa only [map_sum, map_mul, map_intCast, map_pow, map_zero,
      PadicInt.Coe.ringHom_apply] using hz
  rw [ch]; unfold poly; rw [ofFn_eq_sum_monomial, map_sum]
  simp only [aeval_monomial, map_intCast, mul_pow, ← pow_mul]
  calc
    _ = ∑ i : Fin (n + 1), (2 : ℚ_[2]) ^ v * ((b i : ℚ_[2]) * (y : ℚ_[2]) ^ i.val) := by
      apply sum_congr rfl; intro i _
      have e : ((a i : ℤ) : ℚ_[2]) * 2 ^ (s * i.val) = 2 ^ v * (b i : ℚ_[2]) := by
        exact_mod_cast (scale i)
      linear_combination (y : ℚ_[2]) ^ i.val * e
    _ = 0 := by rw [← mul_sum, z, mul_zero]

private def s6 (i : Fin 6) : ℕ :=
  ![3, 7, 13, 15, 17, 25] i

private def r6 (i : Fin 6) : ℕ :=
  ![2915, 627, 2747, 1331, 3715, 3579] i

private def v6 (i : Fin 6) : ℕ :=
  ![18, 38, 62, 68, 72, 80] i

private lemma test6 : ∀ i : Fin 6, check a6 (s6 i) (v6 i) (r6 i) := by decide +kernel

private def s9 (i : Fin 9) : ℕ :=
  ![3, 7, 13, 15, 17, 25, 29, 31, 33] i

private def r9 (i : Fin 9) : ℕ :=
  ![2915, 627, 2747, 1331, 3715, 1243, 2803, 1843, 2883] i

private def v9 (i : Fin 9) : ℕ :=
  ![27, 59, 101, 113, 123, 155, 167, 171, 173] i

private lemma test9 : ∀ i : Fin 9, check a9 (s9 i) (v9 i) (r9 i) := by decide +kernel

private def s12 (i : Fin 12) : ℕ :=
  ![3, 7, 13, 15, 17, 25, 29, 31, 33, 37, 47, 49] i

private def r12 (i : Fin 12) : ℕ :=
  ![2915, 627, 2747, 1331, 3715, 1243, 3315, 1843, 35, 1123, 2507, 2587] i

private def v12 (i : Fin 12) : ℕ :=
  ![36, 80, 140, 158, 174, 230, 254, 264, 272, 284, 304, 306] i

private lemma test12 : ∀ i : Fin 12, check a12 (s12 i) (v12 i) (r12 i) := by
  decide +kernel

/-- **Dyadic eigenvalue digits of finite weight-zero Hecke sections.**
Use the positive-index weight-zero operator at two and radius $1/2$. For $N=6,9,12$,
take its principal section $M_N$ on the first $N$ scaled powers of the modular parameter.
Its coefficient at $1\le i,j\le N$ is
$$s_{ij}=3i\,2^{2i+2j-1}\frac{(i+j-1)!}{(2i-j)!(2j-i)!}$$
if $j\le2i$ and $i\le2j$, and zero otherwise. The twelve eigenvalue valuations for
$N=12$, with $v(2)=1$, are $3,7,13,15,17,25,29,31,33,37,47,49$. The two smaller
sections give the initial six and nine valuations. In increasing valuation $s$,
the odd parts $\lambda/2^s$ modulo $4096$ are:

* At $N=6$: $2915,627,2747,1331,3715,3579$.
* At $N=9$: $2915,627,2747,1331,3715,1243,2803,1843,2883$.
* At $N=12$: $2915,627,2747,1331,3715,1243,3315,1843,35,1123,2507,2587$.

Triangular factorizations at $N+1$ rational arguments determine the actual
characteristic polynomial by interpolation. For each valuation $s$, substitute
$2^s U$ in that polynomial and remove the common power of two. The prescribed
odd residue gives a zero modulo $4096$ with odd derivative; Hensel's lemma gives
a root in the specified residue class. The valuations distinguish $N$ roots of a
monic polynomial of degree $N$, so none are missing. No precision for a limiting
overconvergent eigenvalue is asserted.

Source: F. Calegari, [Congruences between modular forms](https://swc-math.github.io/aws/2013/2013CalegariLectureNotes.pdf#page=53),
§5.1, pp. 52–53, and student project §6.1.1, p. 57. The formula for the operator
and the finite-section method are inputs; the three spectra are derived here. -/
public theorem dyadic_eigenvalue_digits_of_three_finite_weight_zero_hecke_sections :
    let M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := fun i j =>
      let u := i.val + 1
      let v := j.val + 1
      ((if v ≤ 2 * u ∧ u ≤ 2 * v then
            3 * u * (u + v - 1).factorial * 2 ^ (2 * u + 2 * v - 1) /
              ((2 * u - v).factorial * (2 * v - u).factorial)
          else 0 :
          ℕ) :
        ℚ)
    let result (n : ℕ) (s r : Fin n → ℕ) : Prop :=
      (∀ i j, i < j → s i < s j) ∧
        ∀ i,
          r i % 2 = 1 ∧
            ∃ y : ℤ_[2],
              PadicInt.toZModPow 12 y = (r i : ZMod (2 ^ 12)) ∧
                Polynomial.aeval ((2 : ℚ_[2]) ^ (s i) * (y : ℚ_[2])) (M n).charpoly = 0
    (∀ i j : Fin 12, let u := i.val + 1; let v := j.val + 1
      v ≤ 2 * u → u ≤ 2 * v → (2 * u - v).factorial * (2 * v - u).factorial ∣
        3 * u * (u + v - 1).factorial * 2 ^ (2 * u + 2 * v - 1)) ∧
    result 6 ![3, 7, 13, 15, 17, 25] ![2915, 627, 2747, 1331, 3715, 3579] ∧
      result 9 ![3, 7, 13, 15, 17, 25, 29, 31, 33]
          ![2915, 627, 2747, 1331, 3715, 1243, 2803, 1843, 2883] ∧
        result 12 ![3, 7, 13, 15, 17, 25, 29, 31, 33, 37, 47, 49]
          ![2915, 627, 2747, 1331, 3715, 1243, 3315, 1843, 35, 1123, 2507, 2587] := by
  intro M result
  refine ⟨by decide +kernel, ⟨by decide +kernel, ?_⟩, ⟨by decide +kernel, ?_⟩,
    ⟨by decide +kernel, ?_⟩⟩
  · intro i; have t := test6 i; refine ⟨t.2.2.2, ?_⟩
    exact rootOfTest a6 (s6 i) (v6 i) (r6 i) char6 t
  · intro i; have t := test9 i; refine ⟨t.2.2.2, ?_⟩
    exact rootOfTest a9 (s9 i) (v9 i) (r9 i) char9 t
  · intro i; have t := test12 i; refine ⟨t.2.2.2, ?_⟩
    exact rootOfTest a12 (s12 i) (v12 i) (r12 i) char12 t


end FiniteDyadicHeckeSections
