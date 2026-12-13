/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Two finite congruence ideals at Hilbert level seventeen
-/
namespace SeventeenHeckeOrder
open Finset Matrix
private abbrev V :=
  Fin 4 → ℤ

private def table : Fin 4 → Fin 4 → V :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 2, 0], ![0, 0, 0, 1], ![-2, -6, 3, 4]],
    ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, -3, 2, 2], ![-1, -13, 0, 10]],
    ![![0, 0, 0, 1], ![-2, -6, 3, 4], ![-1, -13, 0, 10], ![-7, -61, 4, 40]]]

private def ev : Fin 5 → V :=
  ![![0, 1, 0, 0], ![6, 0, -5, 1], ![-1, -3, 2, 0], ![-4, 0, 4, -1], ![-6, 4, 6, -2]]

private def target : Fin 2 → Fin 5 → ℤ :=
  ![![5, 6, 10, 12, 20], ![-3, -2, -6, 0, -4]]

private def hn : Fin 2 → Fin 4 → V :=
  ![![![58, 53, 16, 22], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![2, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]

private def sectionM : Fin 2 → Fin 20 → Fin 4 → ℤ :=
  ![![![-11, -10, -6, -7], ![-1, -1, 0, 1], ![-1, -1, 0, 0], ![-1, -1, -1, -2],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![21, -20, -264, 162], ![-1, 1, 10, -6], ![-14, 14, 183, -112], ![3, -3, -39, 24],
      ![-7, 7, 91, -56], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
      ![0, 0, 0, 0]]]

private def basis (i j : Fin 4) : ℤ :=
  if j = i then 1 else 0

private def times (a b : V) (k : Fin 4) : ℤ :=
  ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * table i j k

private def products (a : Fin 2) (i : Fin 4) (j : Fin 20) : ℤ :=
  let s : Fin 5 := ⟨j.val / 4, by have := j.isLt; omega⟩
  let k : Fin 4 := ⟨j.val % 4, by omega⟩
  times (fun h => ev s h - target a s * basis 0 h) (basis k) i

private def q (a : Fin 2) : ℤ :=
  ![58, 2] a

private def charVal (_a : Fin 2) (x : V) : ℤ :=
  x 0 + 5 * x 1 + 42 * x 2 + 36 * x 3

private def inIdeal (a : Fin 2) (v : V) : Prop :=
  ∃ w : Fin 20 → ℤ, ∀ i, v i = ∑ j : Fin 20, products a i j * w j

private lemma dataOK :
    (∀ a : Fin 2,
        ∀ i j : Fin 4, ∑ k : Fin 20, products a i k * sectionM a k j = hn a i j) ∧
      (∀ a : Fin 2, ∀ j : Fin 20, q a ∣ charVal a (fun i => products a i j)) :=
  by refine ⟨by decide +kernel, by decide +kernel⟩

private lemma divisor (a : Fin 2) (v : V) : inIdeal a v ↔ q a ∣ charVal a v := by
  constructor
  · rintro ⟨w, hw⟩
    have e : charVal a v = ∑ j : Fin 20, charVal a (fun i => products a i j) * w j := by
      simp only [charVal, hw, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
    rw [e]; exact Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_left (dataOK.2 a j) _)
  · rintro ⟨k, hk⟩
    let x : V :=
      ![k - ((hn a 0 1 + 5) / q a) * v 1 - ((hn a 0 2 + 42) / q a) * v 2 -
          ((hn a 0 3 + 36) / q a) * v 3,
        v 1, v 2, v 3]
    have hx (i : Fin 4) : v i = ∑ j : Fin 4, hn a i j * x j := by
      change v 0 + 5 * v 1 + 42 * v 2 + 36 * v 3 = q a * k at hk
      fin_cases a <;> fin_cases i <;> simp [hn, x, q, Fin.sum_univ_succ] at hk ⊢ <;> omega
    refine ⟨fun j => ∑ k : Fin 4, sectionM a j k * x k, ?_⟩
    intro i; rw [hx i]; simp only [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (dataOK.1 a i _)]

private def evaluate {K : Type*} [Field K] [CharZero K] (e : K) (v : V) : K :=
  (v 0 : K) + (v 1 : K) * e + (v 2 : K) * ((e ^ 2 + 1) / 2) +
    (v 3 : K) * ((e ^ 3 + e) / 2)

private lemma evMult {K : Type*} [Field K] [CharZero K] (e : K)
    (he : e ^ 4 - 4 * e ^ 3 - 2 * e ^ 2 + 8 * e + 1 = 0) (a b : V) :
    evaluate e (times a b) = evaluate e a * evaluate e b := by
  let B : Fin 4 → K := ![1, e, (e ^ 2 + 1) / 2, (e ^ 3 + e) / 2]
  have expansion (v : V) : evaluate e v = ∑ i : Fin 4, (v i : K) * B i := by
    simp [evaluate, B, Fin.sum_univ_succ]; ring
  have mulB (i j : Fin 4) : ∑ k : Fin 4, (table i j k : K) * B k = B i * B j := by
    fin_cases i <;> fin_cases j
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]; ring
    · norm_num [table, B, Fin.sum_univ_succ]; ring
    · norm_num [table, B, Fin.sum_univ_succ]; linear_combination (-1 / 2) * he
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]; ring
    · norm_num [table, B, Fin.sum_univ_succ]; linear_combination (-1 / 4) * he
    · norm_num [table, B, Fin.sum_univ_succ]; linear_combination (-(e + 4) / 4) * he
    · norm_num [table, B, Fin.sum_univ_succ]
    · norm_num [table, B, Fin.sum_univ_succ]; linear_combination (-1 / 2) * he
    · norm_num [table, B, Fin.sum_univ_succ]; linear_combination (-(e + 4) / 4) * he
    · norm_num [table, B, Fin.sum_univ_succ]
      linear_combination (-(e ^ 2 + 4 * e + 20) / 4) * he
  rw [expansion, expansion, expansion, Finset.sum_mul]
  simp only [times, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; apply sum_congr rfl; intro i _; rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _
  calc
    _ = (a i : K) * (b j : K) * (∑ k : Fin 4, (table i j k : K) * B k) := by
      rw [Finset.mul_sum]; apply sum_congr rfl; intro k _; ring
    _ = _ := by rw [mulB]; ring

private def trace (v : V) : ℤ :=
  ∑ i : Fin 4, times v (basis i) i

private def powers : Fin 4 → V :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 0, 2, 0], ![0, -1, 0, 2]]

private def gram (b : Fin 4 → V) : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  trace (times (b i) (b j))

private lemma discr : (gram basis).det = 6224 ∧ (gram powers).det = 99584 := by
  constructor <;> rw [det_succ_row_zero] <;>
      simp only [det_fin_three, submatrix_apply] <;>
    decide +kernel

private lemma integral (v : V) :
    (∃ p : V, ∀ i, v i = ∑ j : Fin 4, p j * powers j i) ↔ 2 ∣ v 2 ∧ 2 ∣ v 3 := by
  constructor
  · rintro ⟨p, h⟩
    exact
      ⟨⟨p 2, by simpa [powers, Fin.sum_univ_succ, mul_comm] using h 2⟩,
        ⟨p 3, by simpa [powers, Fin.sum_univ_succ, mul_comm] using h 3⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; refine ⟨![v 0 + a, v 1 + b, a, b], ?_⟩; intro i
    fin_cases i <;> simp [powers, Fin.sum_univ_succ, ha, hb, mul_comm]

private def coeffs {K : Type*} [Field K] [CharZero K] (e : K) : Fin 5 → K :=
  ![e, (e ^ 3 - 5 * e ^ 2 + e + 7) / 2, e ^ 2 - 3 * e, (-e ^ 3 + 4 * e ^ 2 - e - 4) / 2,
    -e ^ 3 + 3 * e ^ 2 + 3 * e - 3]

private lemma evCoeffs {K : Type*} [Field K] [CharZero K] (e : K) (j : Fin 5) :
    evaluate e (ev j) = coeffs e j := by
  fin_cases j <;> norm_num [ev, evaluate, coeffs] <;> ring

private lemma genRing {K : Type*} [Field K] [CharZero K] (e : K)
    (he : e ^ 4 - 4 * e ^ 3 - 2 * e ^ 2 + 8 * e + 1 = 0) :
    ∀ x : K, x ∈ Subring.closure (Set.range (coeffs e)) ↔ ∃ v : V, x = evaluate e v := by
  let R : Subring K :=
    { carrier := Set.range (evaluate e), one_mem' := ⟨basis 0, by simp [basis, evaluate]⟩,
      zero_mem' := ⟨0, by simp [evaluate]⟩,
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by simp [evaluate]; ring⟩,
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, by simp [evaluate]; ring⟩,
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨times a b, evMult e he a b⟩ }
  let S := Subring.closure (Set.range (coeffs e))
  have h (i : Fin 5) : coeffs e i ∈ S := Subring.subset_closure ⟨i, rfl⟩
  have h₁ : e ∈ S := h 0
  have hb : (e ^ 2 + 1) / 2 ∈ S := by
    have eq : (e ^ 2 + 1) / 2 = 2 - coeffs e 1 - coeffs e 3 := by norm_num [coeffs]; ring
    rw [eq]; exact S.sub_mem (S.sub_mem (by exact_mod_cast natCast_mem S 2) (h 1)) (h 3)
  have hc : (e ^ 3 + e) / 2 ∈ S := by
    rw [show (e ^ 3 + e) / 2 = e * ((e ^ 2 + 1) / 2) by ring]; exact S.mul_mem h₁ hb
  intro x; constructor
  · intro hx
    have le : S ≤ R :=
      Subring.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨ev i, evCoeffs e i⟩)
    obtain ⟨v, hv⟩ := le hx; exact ⟨v, hv.symm⟩
  · rintro ⟨v, rfl⟩
    exact
      S.add_mem
        (S.add_mem (S.add_mem (intCast_mem S _) (S.mul_mem (intCast_mem S _) h₁))
          (S.mul_mem (intCast_mem S _) hb))
        (S.mul_mem (intCast_mem S _) hc)

private lemma inj {K : Type*} [Field K] [CharZero K] (e : K)
    (h :
      ∀ v : V,
        (v 0 : K) + (v 1 : K) * e + (v 2 : K) * e ^ 2 + (v 3 : K) * e ^ 3 = 0 → v = 0) :
    Function.Injective (evaluate e) := by
  intro u v huv
  let w : V :=
    ![2 * (u 0 - v 0) + (u 2 - v 2), 2 * (u 1 - v 1) + (u 3 - v 3), u 2 - v 2, u 3 - v 3]
  have hw : w = 0 := by
    apply h; dsimp [w]; push_cast; unfold evaluate at huv
    linear_combination 2 * huv
  have h0 := congrFun hw 0; have h1 := congrFun hw 1; have h2 := congrFun hw 2
  have h3 := congrFun hw 3; change 2 * (u 0 - v 0) + (u 2 - v 2) = 0 at h0
  change 2 * (u 1 - v 1) + (u 3 - v 3) = 0 at h1; change u 2 - v 2 = 0 at h2
  change u 3 - v 3 = 0 at h3
  have e0 : u 0 = v 0 := by omega
  have e1 : u 1 = v 1 := by omega
  have e2 : u 2 = v 2 := by omega
  have e3 : u 3 = v 3 := by omega
  funext i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- **Two congruence quotients at Hilbert level seventeen.**
For level $(17)$ over $\mathbf Q(\sqrt5)$ the quartic constituent has coefficient
field $\mathbf Q(e)$ with $e^4-4e^3-2e^2+8e+1=0$. At prime ideal norms
$4,5,9,11,19$ its eigenvalues are respectively
$$e,\quad(e^3-5e^2+e+7)/2,\quad e^2-3e,\quad
(-e^3+4e^2-e-4)/2,\quad-e^3+3e^2+3e-3.$$
The order $R$ generated by these values has integral basis $1,e,(e^2+1)/2$
and $(e^3+e)/2$. The power basis spans a subgroup of index four: precisely the
last two coordinates in the integral basis must be even. The trace discriminants
of the order and the power basis are $6224$ and $99584$, respectively.

Subtract the norm plus one from each eigenvalue. The five differences generate
an ideal $I_E$ with $R/I_E\simeq\mathbf Z/58\mathbf Z$. Subtract instead the
values $-3,-2,-6,0,-4$ of the rational constituent. The differences give
$R/I_f\simeq\mathbf Z/2\mathbf Z$. On the four basis elements the first
quotient takes the values $1,5,42,36$ modulo $58$; reducing modulo two gives
the second quotient. In particular, there is an Eisenstein congruence at $29$
which is absent from this comparison with the rational constituent.
Each quotient is additively generated by one, so the additive identification
sending one to one determines its ring structure. Both ideals use just the five
specified norm classes, not an assumption about every Hecke operator.

Source: posed as an exercise in John Voight, Appendix D of Kartik Prasanna, [Periods and special values of L-functions](https://swc-math.github.io/aws/2011/2011PrasannaNotesProject.pdf#page=60),
§D.1, pp. 57–60, Exercise D.1. The lectures give the field polynomial and the
eigenvalues. The basis, discriminants and two finite congruence quotients are
derived here. -/
public theorem two_congruence_quotients_of_the_level_seventeen_hilbert_hecke_order
    {K : Type*} [Field K] [CharZero K] (e : K)
    (he : e ^ 4 - 4 * e ^ 3 - 2 * e ^ 2 + 8 * e + 1 = 0)
    (hdeg :
      ∀ v : Fin 4 → ℤ,
        (v 0 : K) + (v 1 : K) * e + (v 2 : K) * e ^ 2 + (v 3 : K) * e ^ 3 = 0 → v = 0) :
    let V := Fin 4 → ℤ
    let B (i j : Fin 4) : ℤ := if j = i then 1 else 0
    let val (v : V) : K :=
      (v 0 : K) + (v 1 : K) * e + (v 2 : K) * ((e ^ 2 + 1) / 2) +
        (v 3 : K) * ((e ^ 3 + e) / 2)
    let g : Fin 5 → K :=
      ![e, (e ^ 3 - 5 * e ^ 2 + e + 7) / 2, e ^ 2 - 3 * e,
        (-e ^ 3 + 4 * e ^ 2 - e - 4) / 2, -e ^ 3 + 3 * e ^ 2 + 3 * e - 3]
    Function.Injective val ∧
      (∀ x : K, x ∈ Subring.closure (Set.range g) ↔ ∃ v : V, x = val v) ∧
        ∃ mul : V → V → V,
          ∃ E : Fin 5 → V,
            (∀ a b : V, val (mul a b) = val a * val b) ∧
              (∀ i, val (E i) = g i) ∧
                let pow : Fin 4 → V :=
                  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 0, 2, 0], ![0, -1, 0, 2]]
                let tr (v : V) : ℤ := ∑ i : Fin 4, mul v (B i) i
                let G (b : Fin 4 → V) : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
                  tr (mul (b i) (b j))
                (∀ i : Fin 4, val (pow i) = e ^ i.val) ∧
                  (∀ v : V,
                      (∃ p : V, ∀ i, v i = ∑ j : Fin 4, p j * pow j i) ↔
                        2 ∣ v 2 ∧ 2 ∣ v 3) ∧
                    (G B).det = 6224 ∧
                      (G pow).det = 99584 ∧
                        ∀ a : Fin 2,
                          ∀ v : V,
                            let t : Fin 5 → ℤ :=
                              ![![5, 6, 10, 12, 20], ![-3, -2, -6, 0, -4]] a
                            let q : ℤ := ![58, 2] a
                            (∃ w : Fin 20 → ℤ,
                                ∀ i,
                                  v i =
                                    ∑ j : Fin 20,
                                      let s : Fin 5 :=
                                        ⟨j.val / 4, by have := j.isLt; omega⟩
                                      let k : Fin 4 := ⟨j.val % 4, by omega⟩
                                      mul (fun h => E s h - t s * B 0 h) (B k) i * w j) ↔
                              q ∣ v 0 + 5 * v 1 + 42 * v 2 + 36 * v 3 := by
  intro V B val g
  refine ⟨inj e hdeg, genRing e he, times, ev, evMult e he, evCoeffs e, ?_⟩
  intro pow tr G; refine ⟨?_, integral, discr.1, discr.2, divisor⟩; intro i
  fin_cases i <;> norm_num [val, pow] <;> ring


end SeventeenHeckeOrder
