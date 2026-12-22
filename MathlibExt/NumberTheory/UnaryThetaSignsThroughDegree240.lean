/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib

/-! # Two finite signed unary theta expansions -/

namespace MetaMathlibExt
open Polynomial Finset
private abbrev Row :=
  List ℤ

private def tab (f : ℕ → ℤ) : Row :=
  List.ofFn fun i : Fin 241 ↦ f i

private theorem lookup (f : ℕ → ℤ) (i : Fin 241) : (tab f)[i.val]? = some (f i) := by
  rw [tab, List.getElem?_ofFn, dite_eq_left i.isLt]

private def mulOne (r : Row) (d : ℕ) :=
  List.zipWith (· - ·) r (List.replicate d 0 ++ r)

private def agrees (r : Row) (p : ℤ[X]) :=
  ∀ i : Fin 241, r[i.val]? = some (p.coeff i)

private theorem update {r : Row} {p : ℤ[X]} (ok : agrees r p) (d : ℕ) :
    agrees (mulOne r d) (p * (1 - X ^ d)) := by
  intro i;
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', mulOne, List.getElem?_zipWith, ok i,
    List.getElem?_append, List.length_replicate, List.getElem?_replicate]
  by_cases h : d ≤ i.val
  · have e := ok ⟨i.val - d, by omega⟩; change r[i.val - d]? = _ at e;
    simp [h, not_lt.mpr h, e]
  · simp [h, lt_of_not_ge h]

private noncomputable def prod (l : List ℕ) : ℤ[X] :=
  (l.map (fun d ↦ 1 - X ^ d)).prod

private theorem fold {r p} (ok : agrees r p) (l : List ℕ) :
    agrees (l.foldl mulOne r) (p * prod l) := by
  induction l generalizing r p with
  | nil => simpa [prod] using ok
  | cons d l h =>
    simpa only [List.foldl_cons, prod, List.map_cons, List.prod_cons, mul_assoc] using
      h (update ok d)

private def exps (d : ℕ) :=
  (List.range (240 / d)).map fun j ↦ d * (j + 1)

private def oneR :=
  tab fun k ↦ if k = 0 then 1 else 0

private theorem start : agrees oneR 1 := by intro i; rw [oneR, lookup _ i, coeff_one]

private def theta (b : Bool) (k : ℕ) : ℤ :=
  let n := (24 * k + 1).sqrt
  if n ^ 2 = 24 * k + 1 ∧ n.Coprime 6 then
    if b then (if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1)
    else (if n % 12 = 1 ∨ n % 12 = 11 then 1 else -1)
  else 0

private noncomputable def U : ℤ[X] :=
  ∑ i : Fin 241, monomial i (theta true i)

private theorem Ucoeff (i : Fin 241) : U.coeff i = theta true i := by
  unfold U; rw [finsetSum_coeff]; rw [sum_eq_single i]
  · rw [coeff_monomial, Finsupp.single_eq_same]
  · intro j _ ne;
    simp only [coeff_monomial, Finsupp.single_apply, ite_eq_right (Fin.val_ne_of_ne ne)]
  · simp

private theorem thetaStart : agrees (tab (theta true)) U := by
  intro i
  rw [lookup _ i, Ucoeff]

private def num :=
  exps 1 ++ exps 4 ++ (exps 6 ++ exps 6 ++ exps 6 ++ exps 6 ++ exps 6)

private def den :=
  exps 2 ++ exps 2 ++ exps 3 ++ exps 3 ++ exps 12 ++ exps 12

private theorem signs : (exps 1).foldl mulOne oneR = tab (theta false) := by decide +kernel

private theorem crossed : num.foldl mulOne oneR = den.foldl mulOne (tab (theta true)) := by
  decide +kernel

private noncomputable abbrev E (d : ℕ) :=
  prod (exps d)

private theorem numP : prod num = E 1 * E 4 * (E 6) ^ 5 := by
  simp [num, E, prod, List.map_append, List.prod_append]; ring

private theorem denP : prod den = (E 2) ^ 2 * (E 3) ^ 2 * (E 12) ^ 2 := by
  simp [den, E, prod, List.map_append, List.prod_append]; ring

private theorem eulerCoeff (i : Fin 241) : (E 1).coeff i = theta false i := by
  have h := fold start (exps 1) i; rw [signs, lookup, one_mul] at h;
  exact (Option.some.inj h).symm

private theorem crossCoeff (i : Fin 241) :
    (E 1 * E 4 * (E 6) ^ 5).coeff i = (U * ((E 2) ^ 2 * (E 3) ^ 2 * (E 12) ^ 2)).coeff i := by
  have h := fold start num i; rw [one_mul, numP, crossed, fold thetaStart den i, denP] at h;
  exact (Option.some.inj h).symm

/-- **The two unary theta sign patterns through degree 240**

After removing $q^{1/24}$ write $E_d=\prod_{dj\le240,\,j\ge1}(1-q^{dj})$. The quotient
$U=E_1E_4E_6^5/(E_2^2E_3^2E_{12}^2)$ and $E_1$ have the same support through degree 240:
$24k+1=n^2$ with $n>0$ coprime to 6. The sign for $U$ is positive at $n\equiv\pm1\pmod8$;
for $E_1$ it is positive at $n\equiv\pm1\pmod{12}$. Each other supported sign is negative.
Of the 25 supported coefficients of $U$, 13 are positive and 12 negative. The two signs
differ exactly at $k=2,5,7,12,40,51,57,70,126,145,155,176$. Multiplication by the denominator
checks the quotient identity modulo $q^{241}$.

Source: Don Zagier, [Elliptic Modular Forms and Their Applications](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=30),
§3.1, p. 30, the Euler eta expansion and the final primitive eta-product. The finite
coefficient and sign counts are obtained by multiplying the truncated products. -/
public theorem unary_theta_signs_through_degree_240 :
    let E (d : ℕ) : ℤ[X] := ((List.range (240 / d)).map (fun j ↦ 1 - X ^ (d * (j + 1)))).prod
    let val (b : Bool) (k : ℕ) : ℤ :=
      let n := (24 * k + 1).sqrt
      if n ^ 2 = 24 * k + 1 ∧ n.Coprime 6 then
        if b then (if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1)
        else (if n % 12 = 1 ∨ n % 12 = 11 then 1 else -1)
      else 0
    ∃ U : ℤ[X],
      (∀ k : Fin 241,
          (E 1 * E 4 * (E 6) ^ 5).coeff k =
            (U * ((E 2) ^ 2 * (E 3) ^ 2 * (E 12) ^ 2)).coeff k) ∧
        (∀ k : Fin 241, (E 1).coeff k = val false k ∧ U.coeff k = val true k) ∧
          (univ.filter (fun k : Fin 241 ↦ U.coeff k ≠ 0)).card = 25 ∧
            (univ.filter (fun k : Fin 241 ↦ U.coeff k = 1)).card = 13 ∧
              (univ.filter (fun k : Fin 241 ↦ U.coeff k = -1)).card = 12 ∧
                (univ.filter (fun k : Fin 241 ↦ (E 1).coeff k ≠ U.coeff k)) =
                  { 2, 5, 7, 12, 40, 51, 57, 70, 126, 145, 155, 176 } := by
  intro e v;
  have ep (d : ℕ) : e d = E d := by simp [e, E, prod, exps, List.map_map, Function.comp_def]
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ep]; exact crossCoeff
  · intro i; rw [ep]; exact ⟨eulerCoeff i, Ucoeff i⟩
  · simp only [Ucoeff]; decide +kernel
  · simp only [Ucoeff]; decide +kernel
  · simp only [Ucoeff]; decide +kernel
  · simp only [ep, eulerCoeff, Ucoeff]; decide +kernel

end MetaMathlibExt
