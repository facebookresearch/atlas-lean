/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib

/-! # The smooth relations for a Pell unit -/
namespace MetaMathlibExt
namespace PellSmoothRelations
open Matrix
private def mat : Matrix (Fin 5) (Fin 8) ℤ :=
  Matrix.of
    ![![0, 3, 0, 0, 2, -1, -2, 1], ![0, 1, 1, 0, 0, 0, 0, 1], ![-1, 1, 0, 0, 0, 3, 0, 0],
      ![0, 0, 0, 0, 1, 0, 2, -1], ![-1, 0, 0, 2, -1, 0, 0, 0]]

private def left : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of
    ![![-1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![-3, 10, -1, 0, 0], ![0, 0, 0, 1, 0],
      ![-3, 10, -1, 7, 1]]

private def leftInv : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of
    ![![-1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![3, 10, -1, 0, 0], ![0, 0, 0, 1, 0],
      ![0, 0, -1, -7, 1]]

private def right : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![0, 0, 1, 6, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0, -9], ![0, 0, 0, 0, 0, 0, -2, 9],
      ![0, 0, 0, 0, 1, 0, 0, 5], ![0, 0, 0, 1, 0, -1, 0, 10], ![1, 3, 0, 2, 0, 0, 0, 3],
      ![0, 0, 0, 0, 0, 0, 1, -5], ![0, 0, 0, 0, 0, -1, 2, 0]]

private def rightInv : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![0, -3, 0, 0, -2, 1, 2, -1], ![0, 1, 1, 0, 0, 0, 0, 1], ![1, 0, 10, 0, -6, 0, 6, 7],
      ![0, 0, 0, 0, 1, 0, 2, -1], ![0, 0, 5, 1, 0, 0, 10, 0], ![0, 0, -10, 0, 0, 0, -18, -1],
      ![0, 0, -5, 0, 0, 0, -9, 0], ![0, 0, -1, 0, 0, 0, -2, 0]]

private def asK {a b : ℕ} (K : Type*) [CommRing K] (m : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin a) (Fin b) K :=
  m.map (Int.castRingHom K)

private def diag : Matrix (Fin 5) (Fin 8) ℤ := fun i j ↦
  if j.val = i.val then if i = 4 then 2 else 1 else 0

private lemma cert :
    left * mat * right = diag ∧
      leftInv * left = 1 ∧ left * leftInv = 1 ∧ right * rightInv = 1 ∧ rightInv * right = 1 :=
  by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private def params {K : Type*} [CommRing K] (x : Fin 3 → K) (t : K) : Fin 8 → K :=
  ![0, 0, 0, 0, t, x 0, x 1, x 2]

private abbrev tor (K : Type*) [CommRing K] :=
  { t : K // (2 : K) * t = 0 }

private abbrev ker (K : Type*) [CommRing K] :=
  { x : Fin 8 → K // (asK K mat).mulVec x = 0 }

private def at8 (i : Fin 5) : Fin 8 :=
  ⟨i.val, by omega⟩

private lemma diagV {K : Type*} [CommRing K] (v : Fin 8 → K) (i : Fin 5) :
    (asK K diag).mulVec v i = (if i = 4 then 2 else 1) * v (at8 i) := by
  classical
  have same (j : Fin 8) : j.val = i.val ↔ j = at8 i := by
    change j.val = (at8 i).val ↔ j = at8 i; exact Fin.ext_iff.symm
  dsimp [Matrix.mulVec, dotProduct, asK, diag]; simp only [same];
  by_cases Q : i = 4 <;> simp [Q, ite_mul, apply_ite, Finset.sum_ite_eq']

private lemma diagZero {K : Type*} [CommRing K] (v : Fin 8 → K) :
    (asK K diag).mulVec v = 0 ↔ (∀ i : Fin 4, v (at8 i.castSucc) = 0) ∧ (2 : K) * v 4 = 0 := by
  constructor
  · intro H; refine ⟨fun i ↦ ?_, ?_⟩;
    · have E := congrFun H i.castSucc;
      rw [diagV, ite_eq_right (show i.castSucc ≠ 4 from Fin.castSucc_ne_last i),
        one_mul] at E;
      exact E
    have E := congrFun H 4; rw [diagV, ite_eq_left rfl] at E; exact E
  · rintro ⟨H, T⟩; funext i; rw [diagV]; refine Fin.lastCases ?_ (fun j ↦ ?_) i; · exact T
    rw [ite_eq_right (show j.castSucc ≠ 4 from Fin.castSucc_ne_last j), one_mul, H]; rfl

private def model (K : Type*) [CommRing K] : (Fin 3 → K) × tor K ≃ ker K := by
  obtain ⟨a, b, _, c, d⟩ := cert;
  have A : (asK K left) * (asK K mat) * (asK K right) = asK K diag := by
    simpa only [asK, Matrix.map_mul] using congrArg (asK K) a
  have B : (asK K leftInv) * (asK K left) = 1 := by
    simpa only [asK, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (asK K) b
  have C : (asK K right) * (asK K rightInv) = 1 := by
    simpa only [asK, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (asK K) c
  have D : (asK K rightInv) * (asK K right) = 1 := by
    simpa only [asK, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
      congrArg (asK K) d
  let v := asK K right; let w := asK K rightInv; let m := asK K mat
  have H (x : Fin 8 → K) : m.mulVec (v.mulVec x) = 0 ↔ (asK K diag).mulVec x = 0 := by
    rw [← A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; constructor;
    · intro h; rw [h, Matrix.mulVec_zero]
    intro h; change (asK K left).mulVec (m.mulVec (v.mulVec x)) = 0 at h;
    have E := congrArg (fun z ↦ (asK K leftInv).mulVec z) h;
    change (asK K leftInv).mulVec ((asK K left).mulVec (m.mulVec (v.mulVec x))) = _ at E;
    rw [Matrix.mulVec_mulVec, B, Matrix.one_mulVec, Matrix.mulVec_zero] at E; exact E
  let f (u : (Fin 3 → K) × tor K) : ker K :=
    ⟨v.mulVec (params u.1 u.2.val),
      (H _).mpr ((diagZero _).mpr ⟨by intro i; fin_cases i <;> rfl, u.2.prop⟩)⟩
  have back (x : ker K) : v.mulVec (w.mulVec x.val) = x.val := by
    rw [Matrix.mulVec_mulVec, C, Matrix.one_mulVec]
  have good (x : ker K) :
    (∀ i : Fin 4, w.mulVec x.val (at8 i.castSucc) = 0) ∧ (2 : K) * w.mulVec x.val 4 = 0 :=
    (diagZero _).mp ((H _).mp (by rw [back]; exact x.prop))
  let g (x : ker K) : (Fin 3 → K) × tor K :=
    (fun i ↦ (w.mulVec x.val) ⟨i.val + 5, by omega⟩, ⟨w.mulVec x.val 4, (good x).2⟩)
  refine ⟨f, g, ?_, ?_⟩
  · intro u;
    have E : w.mulVec (v.mulVec (params u.1 u.2.val)) = params u.1 u.2.val := by
      rw [Matrix.mulVec_mulVec, D, Matrix.one_mulVec]
    apply Prod.ext;
    · funext i;
      fin_cases i <;>
        first
        | exact congrFun E 5
        | exact congrFun E 6
        | exact congrFun E 7
    exact Subtype.ext (congrFun E 4)
  · intro x; apply Subtype.ext; apply Eq.trans _ (back x); apply congrArg (Matrix.mulVec v);
    funext i;
    fin_cases i <;>
      first
      | rfl
      | exact ((good x).1 0).symm
      | exact ((good x).1 1).symm
      | exact ((good x).1 2).symm
      | exact ((good x).1 3).symm

private lemma modCard (m : ℕ) (M : 0 < m) : Nat.card (ker (ZMod m)) = m ^ 3 * (m.gcd 2) := by
  let nz : NeZero m := ⟨M.ne'⟩; let K := ZMod m;
  have T : Nat.card (tor K) = m.gcd 2 := by
    let ψ := nsmulAddMonoidHom (α := K) 2;
    let E : tor K ≃ ψ.ker :=
      (Equiv.refl K).subtypeEquiv
        (fun a ↦ by change (2 : K) * a = 0 ↔ 2 • a = 0; rw [nsmul_eq_mul]; norm_num);
    rw [Nat.card_congr E, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_eq_fintype_card,
      ZMod.card]
  rw [← Nat.card_congr (model K), Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := K), ZMod.card, T]

private def rows : Matrix (Fin 8) (Fin 3) ℤ :=
  Matrix.of
    ![![1, 0, 0], ![1, 0, -9], ![0, -2, 9], ![0, 0, 5], ![-1, 0, 10], ![0, 0, 3], ![0, 1, -5],
      ![-1, 2, 0]]

private def comb (x : Fin 3 → ℤ) : Fin 8 → ℤ :=
  rows.mulVec x

private lemma combModel (x : Fin 3 → ℤ) : (model ℤ (x, ⟨0, mul_zero _⟩)).val = comb x := by
  have eq : ∀ i : Fin 8, right i 5 = rows i 0 ∧ right i 6 = rows i 1 ∧ right i 7 = rows i 2 :=
    by decide +kernel
  funext i; change (asK ℤ right).mulVec (params x 0) i = rows.mulVec x i;
  dsimp [Matrix.mulVec, dotProduct, asK]
  simp only [params, Fin.isValue, Fin.sum_univ_succ, cons_val_zero, mul_zero, cons_val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Finset.univ_unique,
    Fin.default_eq_zero, cons_val_fin_one, Finset.sum_singleton, zero_add]
  rw [(eq i).1, (eq i).2.1, (eq i).2.2]

private lemma kerInt (z : Fin 8 → ℤ) : mat.mulVec z = 0 ↔ ∃! u : Fin 3 → ℤ, comb u = z := by
  constructor
  · intro h; let x : ker ℤ := ⟨z, by simpa [asK] using h⟩;
    obtain ⟨⟨u, t⟩, E⟩ := (model ℤ).surjective x;
    have Z : t = ⟨0, mul_zero _⟩ :=
      Subtype.ext (by change t.val = 0; have H := t.prop; omega);
    rw [Z] at E; refine ⟨u, (combModel u).symm.trans (congrArg Subtype.val E), ?_⟩; intro y H;
    have F : (model ℤ) (y, ⟨0, mul_zero _⟩) = model ℤ (u, ⟨0, mul_zero _⟩) :=
      Subtype.ext
        (by
          rw [combModel, combModel, H];
          exact (congrArg Subtype.val E).symm.trans (combModel u));
    exact congrArg Prod.fst ((model ℤ).injective F)
  · rintro ⟨u, H, _⟩; rw [← H, ← combModel];
    exact (by simpa [asK] using (model ℤ (u, ⟨0, mul_zero _⟩)).prop)

private lemma imageChar (b : Fin 5 → ℤ) :
    (∃ z : Fin 8 → ℤ, mat.mulVec z = b) ↔ 2 ∣ b 0 + b 2 + b 3 + b 4 := by
  obtain ⟨A, B, C, D, E⟩ := cert;
  have L : (left.mulVec b) 4 = -3 * b 0 + 10 * b 1 - b 2 + 7 * b 3 + b 4 := by
    dsimp [Matrix.mulVec, dotProduct, left]; simp [Fin.sum_univ_succ]; ring
  have iffL : 2 ∣ left.mulVec b 4 ↔ 2 ∣ b 0 + b 2 + b 3 + b 4 := by rw [L]; omega
  rw [← iffL]; constructor
  · rintro ⟨z, rfl⟩;
    have V : right.mulVec (rightInv.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, D, Matrix.one_mulVec]
    have Q : diag.mulVec (rightInv.mulVec z) = left.mulVec (mat.mulVec z) := by
      rw [← A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, V]
    have T := congrFun Q 4; have X := diagV (K := ℤ) (rightInv.mulVec z) 4;
    use (rightInv.mulVec z) 4; rw [← T]; simpa [asK, show at8 4 = 4 from rfl] using X
  · rintro ⟨t, T⟩; let w := left.mulVec b;
    let x : Fin 8 → ℤ := ![w 0, w 1, w 2, w 3, t, 0, 0, 0]; use right.mulVec x;
    have Q : diag.mulVec x = w := by
      funext i; have H := diagV (K := ℤ) x i;
      have F : diag.mulVec x i = (if i = 4 then 2 else 1) * x (at8 i) := by
        simpa [asK] using H
      rw [F]; fin_cases i <;> simp [x, at8, w, T]
    rw [← A, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at Q;
    have X := congrArg (fun z ↦ leftInv.mulVec z) Q;
    change
      leftInv.mulVec (left.mulVec (mat.mulVec (right.mulVec x))) =
        leftInv.mulVec (left.mulVec b) at X;
    have Q' :
      (leftInv * left).mulVec (mat.mulVec (right.mulVec x)) = (leftInv * left).mulVec b := by
      simpa only [← Matrix.mulVec_mulVec] using X
    simpa only [B, Matrix.one_mulVec] using Q'

private def ab : Fin 8 → ℤ × ℤ :=
  ![(2156, 1), (2162, 1), (2175, 1), (2184, 1), (2187, 1), (4341, 2), (4351, 2), (4389, 2)]

private def ps : Fin 5 → ℕ :=
  ![5, 13, 17, 23, 31]

private def rs : Fin 5 → ℤ :=
  ![2, 4, 3, 2, 14]

private def exponent (i : Fin 5) (j : Fin 8) : ℤ :=
  let a := (ab j).1;
  let b := (ab j).2;
  let p := ps i;
  let e : ℤ := (a ^ 2 - 4729494 * b ^ 2).natAbs.factorization p;
  if a ≡ b * rs i [ZMOD (p : ℤ)] then e else -e

private lemma factors : mat = Matrix.of exponent := by decide +kernel

private abbrev K :=
  QuadraticAlgebra ℚ 4729494 0

private def numer (i : Fin 8) : K :=
  ⟨((ab i).1 : ℚ), ((ab i).2 : ℚ)⟩

private def denom (i : Fin 8) : K :=
  ⟨((ab i).1 : ℚ), -((ab i).2 : ℚ)⟩

private def fieldPair (q : ℚ × ℚ) : K :=
  ⟨q.1, q.2⟩

private def ratios : Fin 8 → K := fun i ↦
  fieldPair
    ((![(-60895 / 527, -28 / 527), (-4701869 / 27625, -2162 / 27625), (108737 / 13, 50 / 13),
          (226175 / 961, 104 / 961), (3170821 / 17825, 1458 / 17825),
          (-12587419 / 24565, -5788 / 24565), (37849177 / 13225, 17404 / 13225),
          (165287 / 1495, 76 / 1495)] :
        Fin 8 → ℚ × ℚ)
      i)

private def conjug (z : K) : K :=
  ⟨z.re, -z.im⟩

private lemma ratioData :
    (∀ i : Fin 8, ratios i * denom i = numer i) ∧
      ∀ i : Fin 8, ratios i * conjug (ratios i) = 1 :=
  by decide +kernel

private def units (i : Fin 8) : Kˣ :=
  ⟨ratios i, conjug (ratios i), ratioData.2 i, (mul_comm ..).trans (ratioData.2 i)⟩

private def unit : K :=
  ⟨109931986732829734979866232821433543901088049, 50549485234315033074477819735540408986340⟩

private def bigU : Kˣ :=
  ⟨unit, conjug unit, by decide +kernel, by decide +kernel⟩

private def evalVec (z : Fin 8 → ℤ) : Kˣ :=
  ∏ i, units i ^ z i

private lemma onBasis :
    (∀ j : Fin 3, evalVec (fun i ↦ rows i j) = if j = 2 then bigU else 1) := by decide +kernel

private lemma fullEval (u : Fin 3 → ℤ) : evalVec (comb u) = bigU ^ (u 2) := by
  have eq (i : Fin 8) : units i ^ comb u i = ∏ j : Fin 3, (units i ^ rows i j) ^ (u j) := by
    simp only [comb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.prod_univ_three,
      _root_.zpow_add, _root_.zpow_mul]
  change (∏ i : Fin 8, units i ^ comb u i) = _; simp_rw [eq]; rw [Finset.prod_comm];
  have G (j : Fin 3) :
    (∏ i : Fin 8, (units i ^ rows i j) ^ (u j)) = (if j = 2 then bigU else 1) ^ (u j) := by
    rw [Finset.prod_zpow]; exact congrArg (fun z : Kˣ ↦ z ^ (u j)) (onBasis j)
  simp_rw [G]; rw [Fin.prod_univ_three]; simp

private lemma infinitePow (k : ℤ) : bigU ^ k = 1 ↔ k = 0 := by
  have P (n : ℕ) :
    0 < ((bigU : K) ^ n).re ∧ 0 ≤ ((bigU : K) ^ n).im ∧ (n ≠ 0 → 1 < ((bigU : K) ^ n).re) := by
    induction n with
    | zero => norm_num [show (1 : K).re = 1 from rfl, show (1 : K).im = 0 from rfl]
    | succ n ih =>
      rw [pow_succ];
      change 0 < ((bigU : K) ^ n).re * unit.re + 4729494 * ((bigU : K) ^ n).im * unit.im ∧ _;
      have R : 1 < unit.re := by decide +kernel
      have I : 0 < unit.im := by decide +kernel
      have A : 1 ≤ ((bigU : K) ^ n).re := by
        by_cases h : n = 0; · subst n; rw [pow_zero]; rfl
        exact (ih.2.2 h).le
      change
        _ ∧
          0 ≤
              ((bigU : K) ^ n).re * unit.im + ((bigU : K) ^ n).im * unit.re +
                0 * ((bigU : K) ^ n).im * unit.im ∧
            _;
      have g : 1 < ((bigU : K) ^ n).re * unit.re :=
        lt_of_lt_of_le R (le_mul_of_one_le_left (by linarith) A);
      have j := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (4729494 : ℚ)) ih.2.1) I.le;
      exact
        ⟨by linarith, by
          nlinarith [mul_nonneg ih.1.le I.le,
            mul_nonneg ih.2.1 (le_trans (by norm_num) R.le)],
          fun _ ↦ by
          change 1 < ((bigU : K) ^ n).re * unit.re + 4729494 * ((bigU : K) ^ n).im * unit.im;
          linarith⟩
  constructor
  · intro E;
    have Q : bigU ^ k.natAbs = 1 := by
      cases k with
      | ofNat n => simpa using E
      | negSucc n => simpa using E
    by_contra ne; have pos : 1 < ((bigU : K) ^ k.natAbs).re := (P _).2.2 (by omega);
    have H := congrArg (fun u : Kˣ ↦ u.val.re) Q; change ((bigU : K) ^ k.natAbs).re = 1 at H;
    linarith
  · rintro rfl; simp

end PellSmoothRelations
open PellSmoothRelations Matrix QuadraticAlgebra

/-- **Saturated smooth relations for the cattle Pell unit.**

Set $d=4729494$. Take the eight pairs $(a,b)$ in the order $(2156,1),(2162,1),(2175,1)$,
$(2184,1),(2187,1),(4341,2),(4351,2),(4389,2)$. Use the ratios of $a+b\sqrt d$ to
its conjugate. At the primes $5,13,17,23,31$, orient the split factors by mapping
$\sqrt d$ to $-2,-4,-3,-2,-14$, respectively. The attainable signed exponent vectors
are exactly those with even coordinate sum at $5,17,23,31$. The Smith invariants
are $1,1,1,1,2$; modulo $m\ge1$ there are $m^3\gcd(m,2)$ relations. Over the integers
a basis is $(1,1,0,0,-1,0,0,-1)$, $(0,0,-2,0,0,0,1,2)$ and $(0,-9,9,5,10,3,-5,0)$.
A relation with coordinates $(i,j,k)$ gives the $k$th power of the norm-one unit with
real coefficient 109931986732829734979866232821433543901088049 and radical coefficient
50549485234315033074477819735540408986340. It gives one precisely when $k=0$.

Source: H. W. Lenstra, Jr., [Solving the Pell equation](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2008a/art.pdf#page=15),
MSRI Publications 44 (2008), §§4, 7, pp. 8, 14–17. Lenstra gives the factor base,
relations and unit. The image congruence, modular counts and exact evaluation of the
entire relation lattice are derived here. -/
public theorem saturated_smooth_relations_for_the_cattle_pell_unit (m : ℕ) (M : 0 < m) :
    let ab : Fin 8 → ℤ × ℤ :=
      ![(2156, 1), (2162, 1), (2175, 1), (2184, 1), (2187, 1), (4341, 2), (4351, 2),
        (4389, 2)]
    let p : Fin 5 → ℕ := ![5, 13, 17, 23, 31];
    let r : Fin 5 → ℤ := ![2, 4, 3, 2, 14]
    let A : Matrix (Fin 5) (Fin 8) ℤ := fun i j ↦
      let a := (ab j).1;
      let b := (ab j).2;
      let e : ℤ := (a ^ 2 - 4729494 * b ^ 2).natAbs.factorization (p i);
      if a ≡ b * r i [ZMOD (p i : ℤ)] then e else -e
    let B : Matrix (Fin 8) (Fin 3) ℤ :=
      Matrix.of
        ![![1, 0, 0], ![1, 0, -9], ![0, -2, 9], ![0, 0, 5], ![-1, 0, 10], ![0, 0, 3],
          ![0, 1, -5], ![-1, 2, 0]]
    let Q := QuadraticAlgebra ℚ 4729494 0
    (∃ U U' : Matrix (Fin 5) (Fin 5) ℤ,
        ∃ V V' : Matrix (Fin 8) (Fin 8) ℤ,
          U' * U = 1 ∧
            U * U' = 1 ∧
              V' * V = 1 ∧
                V * V' = 1 ∧
                  U * A * V = fun i j ↦
                    if j.val = i.val then (if i = 4 then 2 else 1) else 0) ∧
      (∀ b : Fin 5 → ℤ, (∃ z, A.mulVec z = b) ↔ 2 ∣ b 0 + b 2 + b 3 + b 4) ∧
        (∀ z : Fin 8 → ℤ, A.mulVec z = 0 ↔ ∃! u : Fin 3 → ℤ, B.mulVec u = z) ∧
          Nat.card { v : Fin 8 → ZMod m // (A.map (Int.castRingHom (ZMod m))).mulVec v = 0 } =
              m ^ 3 * (m.gcd 2) ∧
            ∃ v : Fin 8 → Qˣ,
              ∃ U : Qˣ,
                (∀ i,
                    (v i).val * ⟨((ab i).1 : ℚ), -((ab i).2 : ℚ)⟩ =
                      (⟨((ab i).1 : ℚ), ((ab i).2 : ℚ)⟩ : Q)) ∧
                  U.val =
                      ⟨109931986732829734979866232821433543901088049,
                        50549485234315033074477819735540408986340⟩ ∧
                    ∀ u : Fin 3 → ℤ,
                      (∏ i, (v i) ^ (B.mulVec u i)) = U ^ (u 2) ∧
                        ((∏ i, (v i) ^ (B.mulVec u i)) = 1 ↔ u 2 = 0) :=
  by
  intro ab p r A B Q; have Aeq : A = mat := factors.symm; rw [Aeq];
  obtain ⟨a, b, c, d, e⟩ := cert;
  exact
    ⟨⟨left, leftInv, right, rightInv, b, c, e, d, a⟩, imageChar, kerInt, modCard m M, units,
      bigU, ratioData.1, rfl, fun u ↦
      ⟨fullEval u, (congrArg (· = 1) (fullEval u)).to_iff.trans (infinitePow (u 2))⟩⟩

end MetaMathlibExt
