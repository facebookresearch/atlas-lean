/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Exactness parameters in characteristic nineteen
-/
namespace CubicCartierParameters
open Polynomial Finset
private instance instCartierNineteenPrime : Fact (Nat.Prime 19) :=
  ⟨by decide⟩

private abbrev B :=
  ZMod 19

private def fval {R : Type*} [CommRing R] (i : Fin 6) (x : R) : R :=
  ![x + 2, x ^ 3 + 10 * x ^ 2 + 7 * x + 18, x ^ 2 + 18 * x + 10,
      x ^ 4 + 17 * x ^ 3 + 9 * x ^ 2 + 11 * x + 14, x + 8,
      x ^ 5 + 12 * x ^ 4 + 2 * x ^ 3 + 15 * x + 1]
    i

private noncomputable def pol (i : Fin 6) : B[X] :=
  fval i X

private def deg : Fin 6 → ℕ :=
  ![1, 3, 2, 4, 1, 5]

private def a : Fin 3 → ℕ :=
  ![6, 9, 10]

private def b (_i : Fin 3) : ℕ :=
  12

private def left : Fin 3 → Fin 6 :=
  ![0, 2, 4]

private def right : Fin 3 → Fin 6 :=
  ![1, 3, 5]

private lemma coeffs (i : Fin 6) : (pol i).Monic ∧ (pol i).natDegree = deg i := by
  fin_cases i <;> dsimp [pol, fval, deg] <;> constructor <;>
    first
    | (monicity <;> decide)
    | compute_degree!

private lemma value {K : Type*} [CommRing K] (h : B →+* K) (x : K) (i : Fin 6) :
    (pol i).eval₂ h x = fval i x := by
  fin_cases i <;> simp [pol, fval, eval₂_add, eval₂_mul, eval₂_pow, eval₂_ofNat]

private lemma irreducible (i : Fin 6) : Irreducible (pol i) := by
  have ⟨hm, hd⟩ := coeffs i
  have pos : 0 < deg i := (by decide +kernel : ∀ i : Fin 6, 0 < deg i) i
  apply
    (hm.irreducible_iff_lt_natDegree_lt
        (fun e => by rw [e, natDegree_one] at hd; omega)).mpr
  intro q mon size dv; rw [mem_Ioc, hd] at size
  have lim : deg i ≤ 5 := (by decide +kernel : ∀ i : Fin 6, deg i ≤ 5) i
  have aeq (j : ℕ) (h : q.natDegree = j) : q.coeff j = 1 := h ▸ mon.coeff_natDegree
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with h | h
  · let x : B := -q.coeff 0
    have hq : q.eval x = 0 := by
      rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
      simp [sum_range_succ, aeq _ h, x]
    obtain ⟨g, hg⟩ := dv
    have e : fval i x = 0 := by
      rw [← value (RingHom.id B), hg, eval₂_mul, eval₂_id, hq, zero_mul]
    have ok : ∀ j : Fin 6, 2 ≤ deg j → ∀ x : B, fval j x ≠ 0 := by decide +kernel
    exact ok i (by omega) x e
  · let Q := QuadraticAlgebra B (-q.coeff 0) (-q.coeff 1)
    let w : Q := QuadraticAlgebra.omega; let r : B →+* Q := algebraMap B Q
    have hq : q.eval₂ r w = 0 := by
      rw [Polynomial.eval₂_eq_sum_range' r (n := 3) (by omega)]
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
        aeq _ h, map_one, one_mul]
      change
        (algebraMap B (QuadraticAlgebra B (-q.coeff 0) (-q.coeff 1)) (q.coeff 0)) +
              algebraMap B _ (q.coeff 1) * QuadraticAlgebra.omega +
            QuadraticAlgebra.omega ^ 2 =
          0
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg, map_neg]; ring
    obtain ⟨g, hg⟩ := dv
    have e : fval i w = 0 := by rw [← value r, hg, eval₂_mul, hq, zero_mul]
    have ok :
      ∀ j : Fin 6,
        4 ≤ deg j →
          ∀ c d : B, fval j (QuadraticAlgebra.omega : QuadraticAlgebra B c d) ≠ 0 :=
      by decide +kernel
    exact ok i (by omega) _ _ e

private lemma number {K : Type*} [Field K] [Finite K] [Algebra B K] (i : Fin 6) :
    Nat.card { x : K // fval i x = 0 } =
      (if deg i ∣ Module.finrank B K then deg i else 0) := by
  classical
  let f := pol i; have hi := irreducible i
  let instCartierFactorIrred : Fact (Irreducible f) := ⟨hi⟩
  let A := AdjoinRoot f
  have hn : Module.finrank B A = deg i :=
    (AdjoinRoot.powerBasis (f := f) hi.ne_zero).finrank.trans (coeffs i).2
  let e : (A →ₐ[B] K) ≃ { x : K // fval i x = 0 } :=
    (AdjoinRoot.equiv K B f hi.ne_zero).trans
      (Equiv.subtypeEquivRight fun x => by
        rw [mem_aroots, and_iff_right (show f ≠ 0 from hi.ne_zero), aeval_def]
        exact congrArg (· = 0) (value (algebraMap B K) x i) |> Iff.of_eq)
  rw [← Nat.card_congr e]; by_cases d : deg i ∣ Module.finrank B K
  · rw [ite_eq_left d, FiniteField.natCard_algHom_of_finrank_dvd (hn ▸ d), hn]
  · rw [ite_eq_right d]
    have emp : IsEmpty (A →ₐ[B] K) :=
      ⟨fun x => d (hn ▸ (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨x⟩))⟩
    exact @Nat.card_of_isEmpty _ emp

private noncomputable def G {K : Type*} [Field K] (i : Fin 3) (l : K) : K[X] :=
  (X - 1) ^ (19 - a i) * (X - C l) ^ (19 - b i)

private def scalar : Fin 3 → B :=
  ![6, 18, 8]

private lemma coeff6 {K : Type*} [Field K] [CharP K 19] [Algebra B K] (i : Fin 3)
    (l : K) :
    (G i l).coeff 6 =
      algebraMap B K (scalar i) * l * (if i = 0 then (l - 1) ^ 2 else 1) *
          fval (left i) l *
        fval (right i) l := by
  unfold G; rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [sub_eq_add_neg, ← C_neg, show -(1 : K[X]) = C (-1) by
  simp, coeff_X_add_C_pow]
  fin_cases i <;> dsimp [a, b, left, right, scalar, fval] <;>
            norm_num [sum_range_succ, map_ofNat, Nat.choose] <;>
          ring_nf <;>
        reduce_mod_char! <;>
      ring_nf <;>
    reduce_mod_char!

private lemma derivativeTest {K : Type*} [Field K] [CharP K 19] (P : K[X]) :
    (∃ S : K[X], S.derivative = P) ↔ ∀ j : ℕ, 19 ∣ j + 1 → P.coeff j = 0 := by
  classical
  constructor
  · rintro ⟨S, rfl⟩ j h
    rw [coeff_derivative,
      show (j : K) + 1 = 0 by
        rw [← Nat.cast_succ]
        exact (CharP.cast_eq_zero_iff K 19 _).mpr h,
      mul_zero]
  · intro h; let d := P.natDegree + 2
    let S := ofFn d (fun i => P.coeff (i.val - 1) / (i.val : K)); refine ⟨S, ?_⟩; ext j
    rw [coeff_derivative, ← Nat.cast_succ]; by_cases hj : j + 1 < d
    · dsimp only [S]; rw [ofFn_coeff_eq_val_of_lt _ hj]; dsimp only [Nat.add_sub_cancel]
      by_cases z : 19 ∣ j + 1
      · have zz : ((j + 1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K 19 _).mpr z
        simp [h j z, zz]
      · exact div_mul_cancel₀ _ (fun e => z ((CharP.cast_eq_zero_iff K 19 _).mp e))
    · have hl : P.natDegree < j := by dsimp [d] at hj; omega
      dsimp only [S]
      rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hj), zero_mul,
        coeff_eq_zero_of_natDegree_lt hl]

private lemma exactness {K : Type*} [Field K] [CharP K 19] (i : Fin 3) (l : K) :
    (∃ S : K[X], S.derivative = expand K 3 (G i l)) ↔ (G i l).coeff 6 = 0 := by
  rw [derivativeTest]; constructor
  · intro h
    simpa only [show 18 = 3 * 6 by decide, coeff_expand_mul' (by decide : 0 < 3)] using
      h 18 (by decide)
  · intro h j hj; rw [coeff_expand (by decide : 0 < 3)]; split_ifs with hd
    · have bound : (G i l).natDegree ≤ 20 := by
        unfold G; apply (natDegree_mul_le ..).trans
        have a' := natDegree_pow_le (p := ((X : K[X]) - 1)) (n := 19 - a i)
        have b' := natDegree_pow_le (p := ((X : K[X]) - C l)) (n := 19 - b i)
        rw [natDegree_X_sub_C] at b'
        rw [show ((X : K[X]) - 1).natDegree = 1 by
            simpa only [C_1] using (natDegree_X_sub_C (1 : K))] at a'
        have s : (19 - a i) + (19 - b i) ≤ 20 := by fin_cases i <;> decide
        simp only [Nat.mul_one] at a' b'; omega
      by_cases small : j / 3 ≤ 20
      · have e : j / 3 = 6 := by omega
        simpa only [e] using h
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

private def admiss {K : Type*} [Field K] (i : Fin 3) (l : K) : Prop :=
  l ≠ 0 ∧ l ≠ 1 ∧ ∃ S : K[X], S.derivative = expand K 3 (G i l)

private lemma fmap {K : Type*} [CommRing K] (g : B →+* K) (i : Fin 6) (x : B) :
    g (fval i x) = fval i (g x) := by fin_cases i <;> simp [fval, map_ofNat]

private lemma zeros {K : Type*} [Field K] [Algebra B K] [CharP K 19] (i : Fin 3) (l : K) :
    admiss i l ↔ fval (left i) l = 0 ∨ fval (right i) l = 0 := by
  have non (j : Fin 6) : fval j (0 : K) ≠ 0 ∧ fval j (1 : K) ≠ 0 := by
    let g := algebraMap B K
    have h : ∀ j : Fin 6, fval j (0 : B) ≠ 0 ∧ fval j (1 : B) ≠ 0 := by decide +kernel
    have z := g.injective.ne (h j).1; have u := g.injective.ne (h j).2
    simpa only [fmap, map_zero, map_one] using And.intro z u
  have sc : algebraMap B K (scalar i) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((by decide +kernel : ∀ j : Fin 3, scalar j ≠ 0) i)
  rw [admiss, exactness, coeff6]; constructor
  · rintro ⟨h0, h1, eq⟩
    have u : (if i = 0 then (l - 1) ^ 2 else 1) ≠ 0 := by
      split_ifs <;> simp [sub_ne_zero.mpr h1]
    simpa only [mul_eq_zero, sc, h0, u, false_or] using eq
  · intro h; refine ⟨?_, ?_, ?_⟩
    · rintro rfl; exact h.elim (non _).1 (non _).1
    · rintro rfl; exact h.elim (non _).2 (non _).2
    · rcases h with h | h <;> simp [h]

private lemma disjointRoots {K : Type*} [Field K] [Algebra B K] (i : Fin 3) (x : K)
    (hl : fval (left i) x = 0) (hr : fval (right i) x = 0) : False := by
  have h (j : Fin 6) (v : fval j x = 0) : aeval x (pol j) = 0 := by
    rw [aeval_def, value, v]
  have dv := ((irreducible _).dvd_iff_aeval_eq_zero (h _ hr)).mp (h _ hl)
  have e := natDegree_le_of_dvd dv (irreducible (left i)).ne_zero
  rw [(coeffs _).2, (coeffs _).2] at e
  exact (by decide +kernel : ∀ i : Fin 3, ¬deg (right i) ≤ deg (left i)) i e

private lemma total {K : Type*} [Field K] [Finite K] [Algebra B K] [CharP K 19]
    (i : Fin 3) :
    Nat.card { x : K // admiss i x } =
      (if deg (left i) ∣ Module.finrank B K then deg (left i) else 0) +
        (if deg (right i) ∣ Module.finrank B K then deg (right i) else 0) := by
  classical
  let A := { x : K // fval (left i) x = 0 }; let B' := { x : K // fval (right i) x = 0 }
  let f : A ⊕ B' → { x : K // admiss i x } :=
    Sum.elim (fun x => ⟨x.val, (zeros i x.val).mpr (Or.inl x.property)⟩)
      (fun x => ⟨x.val, (zeros i x.val).mpr (Or.inr x.property)⟩)
  have inj : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact
          congrArg Sum.inl
            (Subtype.ext (congrArg (fun x : { x : K // admiss i x } => x.val) h))
      | inr y =>
        have eq : x.val = y.val := congrArg (fun x : { x : K // admiss i x } => x.val) h
        exact (disjointRoots i x.val x.property (eq ▸ y.property)).elim
    | inr x =>
      cases y with
      | inl y =>
        have eq : x.val = y.val := congrArg (fun x : { x : K // admiss i x } => x.val) h
        exact (disjointRoots i x.val (eq ▸ y.property) x.property).elim
      | inr y =>
        exact
          congrArg Sum.inr
            (Subtype.ext (congrArg (fun x : { x : K // admiss i x } => x.val) h))
  have sur : Function.Surjective f := by
    rintro ⟨x, hx⟩; rcases (zeros _ _).mp hx with u | v
    · exact ⟨Sum.inl ⟨x, u⟩, rfl⟩
    · exact ⟨Sum.inr ⟨x, v⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_sum]
  exact congrArg₂ Nat.add (number (K := K) (left i)) (number (K := K) (right i))

/-- **Exact differential parameters with cubic symmetry in characteristic nineteen.**
For $K=\mathbf F_{19^r}$ and $\lambda\ne0,1$, take
$\omega=dx/((x^3-1)^a(x^3-\lambda)^b)$. With $b=12$, the numbers of parameters
for which $\omega$ is exact are $1+3[3\mid r]$ at $a=6$, $2[2\mid r]+4[4\mid r]$
at $a=9$, and $1+5[5\mid r]$ at $a=10$. Brackets denote truth values. The least
extension degrees containing all the parameters are $3,4,5$, respectively.
Over $\mathbf F_{19}$ the first case admits only $17$, the second none, and the third
only $11$. These are counts for the explicit differentials, not liftability claims.

Use the Cartier criterion in characteristic nineteen. Multiplication by the
nineteenth power $((x^3-1)(x^3-\lambda))^{19}$ reduces the problem to integrating
$G(x^3)dx$, where $G(z)=(z-1)^{19-a}(z-\lambda)^7$. A polynomial derivative has
zero coefficients at exponents congruent to $18$ modulo $19$, and this condition
also suffices. Only exponent $18$ can contribute, so test the coefficient of $z^6$.
After scaling to be monic, its factorizations for $a=6,9,10$ are respectively
$\lambda(\lambda-1)^2(\lambda+2)(\lambda^3+10\lambda^2+7\lambda+18)$,
$\lambda(\lambda^2+18\lambda+10)(\lambda^4+17\lambda^3+9\lambda^2+11\lambda+14)$,
and $\lambda(\lambda+8)(\lambda^5+12\lambda^4+2\lambda^3+15\lambda+1)$.
Every nonlinear factor is irreducible. A degree-$d$ irreducible contributes $d$
roots over $K$ exactly when $d\mid r$.

Source: I. Bouw and S. Wewers, [Group actions on curves and the lifting problem](https://swc-math.github.io/aws/2012/2012BouwWewersNotesPreliminary.pdf#page=53),
§5.3, Lemmas 5.8–5.9, pp. 53–55. The notes give the exactness criterion. The
factorizations and the fields of definition of these parameter sets are derived here. -/
public theorem
  exact_differential_parameters_with_cubic_symmetry_in_characteristic_nineteen :
    let a : Fin 3 → ℕ := ![6, 9, 10]
    let Adm (K : Type) [CommRing K] (i : Fin 3) (l : K) : Prop :=
      l ≠ 0 ∧
        l ≠ 1 ∧
          ∃ S : K[X], S.derivative = expand K 3 ((X - 1) ^ (19 - a i) * (X - C l) ^ 7)
    (∀ (K : Type) [Field K] [Finite K] [CharP K 19] [Algebra (ZMod 19) K] (i : Fin 3),
        let r := Module.finrank (ZMod 19) K
        Nat.card { l : K // Adm K i l } =
          ![1 + (if 3 ∣ r then 3 else 0),
              (if 2 ∣ r then 2 else 0) + (if 4 ∣ r then 4 else 0),
              1 + (if 5 ∣ r then 5 else 0)]
            i) ∧
      (∀ i : Fin 3,
        ∀ l : ZMod 19, Adm (ZMod 19) i l ↔ (i = 0 ∧ l = 17) ∨ (i = 2 ∧ l = 11)) := by
  intro a Adm; constructor
  · intro K _ _ _ _ i; let r := Module.finrank B K
    calc
      _ = Nat.card { l : K // admiss i l } := rfl
      _ = _ :=
        (total (K := K) i).trans
          (by fin_cases i <;> dsimp only [left, right, deg] <;> simp <;> rfl)
  · intro i l; change admiss i l ↔ _; have e := zeros i l
    exact
      e.trans
        ((by decide +kernel :
            ∀ i : Fin 3,
              ∀ l : B,
                (fval (left i) l = 0 ∨ fval (right i) l = 0) ↔
                  (i = 0 ∧ l = 17) ∨ (i = 2 ∧ l = 11))
          i l)


end CubicCartierParameters
