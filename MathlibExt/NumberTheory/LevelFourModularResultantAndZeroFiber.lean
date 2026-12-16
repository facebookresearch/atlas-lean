/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ModularPolynomialData
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# The level-four modular resultant and its fiber over zero
-/

namespace ModularCurve
open Polynomial Finset
open scoped IntermediateField
private abbrev T :=
  ZMod 4 × ZMod 4

private def lines : Fin 3 → T :=
  ![(2, 0), (0, 2), (2, 2)]

private def gen : Fin 3 → Fin 2 → T :=
  ![![(1, 0), (1, 2)], ![(0, 1), (2, 1)], ![(1, 1), (1, 3)]]

private def killed : Finset T :=
  {(0, 0), (2, 0), (0, 2), (2, 2)}

private def cyc (x : T) : Finset T :=
  {0, x, x + x, -x}

private abbrev good (H : Finset T) : Prop :=
  H.card = 4 ∧ 0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H

private lemma classify (H : Finset T) (ok : good H) :
    H = killed ∨ ∃ l : Fin 3, ∃ b : Fin 2, H = cyc (gen l b) := by
  classical
  by_cases h : ∀ x ∈ H, x + x = 0
  · left
    apply
      Finset.eq_of_subset_of_card_le
        (fun x hx => (by decide +kernel : ∀ x : T, x + x = 0 → x ∈ killed) x (h _ hx))
    rw [ok.1]; decide +kernel
  · push Not at h; obtain ⟨x, hx, prim⟩ := h
    obtain ⟨l, b, pos⟩ :=
      (by decide +kernel :
          ∀ x : T, x + x ≠ 0 → ∃ l : Fin 3, ∃ b : Fin 2, x = gen l b ∨ x = -gen l b)
        x prim
    have nx : -x ∈ H := by
      rw [show -x = x + x + x from (by decide +kernel : ∀ x : T, -x = x + x + x) x]
      exact ok.2.2 _ (ok.2.2 _ hx _ hx) _ hx
    have sub : cyc x ⊆ H := by
      intro y hy
      simp only [cyc, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ok.2.1
      · exact hx
      · exact ok.2.2 _ hx _ hx
      · exact nx
    have inv : cyc x = cyc (gen l b) := by
      rcases pos with h | h
      · rw [h]
      · rw [h]; exact (by decide +kernel : ∀ l b, cyc (-gen l b) = cyc (gen l b)) l b
    right; refine ⟨l, b, ?_⟩; rw [← inv]; symm; apply eq_of_subset_of_card_le sub
    rw [ok.1, inv]; exact (by decide +kernel : ∀ l b, 4 ≤ (cyc (gen l b)).card) l b

private lemma incidence (l : Fin 3) (H : Finset T) :
    good H ∧ lines l ∈ H ↔ H = killed ∨ H = cyc (gen l 0) ∨ H = cyc (gen l 1) := by
  constructor
  · rintro ⟨ok, mem⟩; rcases classify H ok with eq | ⟨l', b, rfl⟩
    · exact Or.inl eq
    · have h :=
        (by decide +kernel : ∀ l l' b, lines l ∈ cyc (gen l' b) → l = l') l l' b mem
      subst l'; fin_cases b <;> simp
  · rintro (rfl | rfl | rfl) <;> fin_cases l <;> decide +kernel

private noncomputable abbrev phi {R : Type*} [CommRing R] (x : R) : R[X] :=
  X ^ 3 + C (-x ^ 2 + 1488 * x - 162000) * X ^ 2 +
      C (1488 * x ^ 2 + 40773375 * x + 8748000000) * X +
    C (x ^ 3 - 162000 * x ^ 2 + 8748000000 * x - 157464000000000)

private lemma natural {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (phi x).map f = phi (f x) := by simp [phi, map_ofNat]

private lemma degTwo {R : Type*} [CommRing R] (x : R) : (phi x).natDegree ≤ 3 := by
  dsimp [phi]; compute_degree!

private lemma symmetricValue {R : Type*} [CommRing R] (x y : R) :
    (phi x).eval y = (phi y).eval x := by simp [phi]; ring

private lemma swapEval {K : Type*} [CommRing K] (z : K) :
    (phi (X : K[X])).eval (C z) = phi z := by
  dsimp [phi]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]; ring

private lemma resultantFiber {K : Type*} [Field K] (x : K) (y : Fin 3 → K)
    (hy : phi x = ∏ i : Fin 3, (X - C (y i))) :
    (phi (C x : K[X])).resultant (phi (X : K[X])) 3 3 = ∏ i : Fin 3, phi (y i) := by
  have h : phi (C x : K[X]) = ∏ i : Fin 3, (X - C (C (y i))) := by
    rw [← natural (C : K →+* K[X]), hy]
    change (Polynomial.mapRingHom (C : K →+* K[X])) (∏ i : Fin 3, (X - C (y i))) = _
    rw [map_prod]; apply prod_congr rfl; intro i _; simp
  let f (i : Fin 3) : K[X][X] := X - C (C (y i))
  have leading : ∀ i, (f i).Monic := fun i => monic_X_sub_C _
  have deg : (∏ i, f i).natDegree = 3 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => leading i)]; simp [f]
  have combine :=
    resultant_prod_left Finset.univ f (phi (X : K[X])) 3
      (by
        apply Finset.prod_ne_zero_iff.mpr; intro i _; rw [(leading i).leadingCoeff]
        exact one_ne_zero)
      (degTwo _)
  rw [deg] at combine; rw [h]; refine combine.trans ?_; apply prod_congr rfl; intro i _
  change (X - C (C (y i))).resultant (phi (X : K[X])) (X - C (C (y i))).natDegree 3 = _
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ (degTwo _), swapEval]

private abbrev B :=
  ℤ[X][X]

private def allCyclic : Finset (Finset T) :=
  univ.filter (fun H => good H ∧ H ≠ killed)

private def above (i : Fin 3) : Finset (Finset T) :=
  univ.filter (fun H => good H ∧ lines i ∈ H)

private lemma aboveEq (i : Fin 3) : above i = {killed, cyc (gen i 0), cyc (gen i 1)} := by
  ext H; simp [above, incidence]

private lemma allEq :
    allCyclic = univ.image (fun ij : Fin 3 × Fin 2 => cyc (gen ij.1 ij.2)) := by
  ext H; simp only [allCyclic, mem_filter, mem_univ, true_and, mem_image]; constructor
  · rintro ⟨ok, ne⟩; obtain ⟨l, b, eq⟩ := (classify H ok).resolve_left ne
    exact ⟨(l, b), eq.symm⟩
  · rintro ⟨⟨l, b⟩, rfl⟩
    exact (by decide +kernel : ∀ l b, good (cyc (gen l b)) ∧ cyc (gen l b) ≠ killed) l b

private lemma mappedRes {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S) (x : R) :
    (((phi (C x : R[X])).resultant (phi (X : R[X])) 3 3).map e) =
      (phi (C (e x) : S[X])).resultant (phi (X : S[X])) 3 3 := by
  change mapRingHom e _ = _; rw [← resultant_map_map]
  change
    ((phi (C x : R[X])).map (mapRingHom e)).resultant
        ((phi (X : R[X])).map (mapRingHom e)) _ _ =
      _
  rw [natural, natural]; change (phi ((C x).map e)).resultant (phi (X.map e)) _ _ = _
  rw [map_C, map_X]

private lemma composition {K : Type*} [Field K] (ι : ℤ[X] →+* K)
    (inj : Function.Injective ι) (N : B) (j : Finset T → K) (y : Fin 3 → K)
    (full : j killed = ι X) (two : phi (ι X) = ∏ i : Fin 3, (X - C (y i)))
    (next : ∀ i, phi (y i) = ∏ H ∈ above i, (X - C (j H)))
    (four : N.map ι = ∏ H ∈ allCyclic, (X - C (j H))) :
    (phi (C X : B)).resultant (phi (X : B)) 3 3 = (X - C X) ^ 3 * N := by
  classical
  apply Polynomial.map_injective ι inj
  rw [mappedRes, resultantFiber _ y two, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C, four, allEq,
    prod_image
      (fun a _ b _ eq =>
        (by decide +kernel :
            ∀ a b : Fin 3 × Fin 2, cyc (gen a.1 a.2) = cyc (gen b.1 b.2) → a = b)
          a b eq),
    Fintype.prod_prod_type]
  simp_rw [next, aboveEq]
  have n0 (i : Fin 3) : killed ∉ ({cyc (gen i 0), cyc (gen i 1)} : Finset _) :=
    (by decide +kernel : ∀ i, killed ∉ ({cyc (gen i 0), cyc (gen i 1)} : Finset _)) i
  have n1 (i : Fin 3) : cyc (gen i 0) ≠ cyc (gen i 1) :=
    (by decide +kernel : ∀ i, cyc (gen i 0) ≠ cyc (gen i 1)) i
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, prod_insert (n0 _), prod_pair (n1 _),
    full]
  ring

private noncomputable abbrev quad : ℤ[X] :=
  X ^ 2 - C 2835810000 * X + C 6549518250000

private lemma fiberZero (N : B)
    (h : (phi (C X : B)).resultant (phi (X : B)) 3 3 = (X - C X) ^ 3 * N) :
    N.map (evalRingHom 0) = quad ^ 3 := by
  have eq := congrArg (fun f : B => f.map (evalRingHom (0 : ℤ))) h
  rw [mappedRes, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
    map_C] at eq
  change
    (phi (C (eval 0 X) : ℤ[X])).resultant (phi (X : ℤ[X])) 3 3 =
      (X - C (eval 0 X)) ^ 3 * _ at eq
  rw [eval_X, C_0, sub_zero] at eq
  have cube : phi (0 : ℤ[X]) = (X - C (54000 : ℤ[X])) ^ 3 := by
    simp [phi, map_ofNat]
    ring
  rw [cube, resultant_X_sub_C_pow_left _ _ _ _ (degTwo _)] at eq
  rw [show (54000 : ℤ[X]) = C (54000 : ℤ) from (map_ofNat C 54000).symm, swapEval] at eq
  have fact : phi (54000 : ℤ) = X * quad := by dsimp [phi, quad]; norm_num; ring
  rw [fact, mul_pow] at eq; exact mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) eq.symm

private noncomputable abbrev radical : ℂ :=
  (Real.sqrt 3 : ℝ)

private noncomputable abbrev plus : ℂ :=
  1417905000 + 818626500 * radical

private noncomputable abbrev minus : ℂ :=
  1417905000 - 818626500 * radical

private lemma rootsData :
    quad.map (Int.castRingHom ℂ) = (X - C plus) * (X - C minus) ∧
      plus ≠ minus ∧
        (IntermediateField.adjoin ℚ { plus }) = IntermediateField.adjoin ℚ { radical } ∧
          (IntermediateField.adjoin ℚ { minus }) =
            IntermediateField.adjoin ℚ { radical } := by
  have sq : radical ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have nz : radical ≠ 0 := by intro h; rw [h] at sq; norm_num at sq
  have face : quad.map (Int.castRingHom ℂ) = (X - C plus) * (X - C minus) := by
    change
      (mapRingHom (Int.castRingHom ℂ))
          (X ^ 2 - C (2835810000 : ℤ) * X + C (6549518250000 : ℤ)) =
        _
    simp [plus, minus, map_ofNat]
    have h : C radical ^ 2 = (3 : ℂ[X]) := by rw [← map_pow, sq, map_ofNat]
    linear_combination 818626500 ^ 2 * h
  have field (u : ℚ) (hu : u ≠ 0) :
    IntermediateField.adjoin ℚ {(1417905000 : ℂ) + (u : ℂ) * radical} =
      IntermediateField.adjoin ℚ { radical } := by
    let E := IntermediateField.adjoin ℚ ({(1417905000 : ℂ) + (u : ℂ) * radical} : Set ℂ)
    let K := IntermediateField.adjoin ℚ ({ radical } : Set ℂ); apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr; simp only [Set.singleton_subset_iff]
      exact
        K.add_mem (K.natCast_mem _)
          (K.mul_mem (K.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ (by simp)))
    · apply IntermediateField.adjoin_le_iff.mpr; simp only [Set.singleton_subset_iff]
      have v : (1417905000 : ℂ) + (u : ℂ) * radical ∈ E :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have z := E.div_mem (E.sub_mem v (E.natCast_mem 1417905000)) (E.algebraMap_mem u)
      change radical ∈ E
      have num :
        (1417905000 + (u : ℂ) * radical - (1417905000 : ℂ)) / (u : ℂ) = radical := by
        field_simp; ring
      rw [← num]; exact z
  refine
    ⟨face, fun eq =>
      nz
        (by
          change
            1417905000 + 818626500 * radical = 1417905000 - 818626500 * radical at eq
          linear_combination eq / 1637253000),
      ?_, ?_⟩
  · simpa [plus] using field 818626500 (by norm_num)
  · simpa [minus, sub_eq_add_neg] using field (-818626500) (by norm_num)

/-- **The level-four modular equation from two successive two-isogenies.**
Eliminating the middle invariant between two copies of the level-two equation gives
the level-four polynomial times the cube of the difference of the two outer invariants.
Three of the nine chains have full two-torsion kernel and return to the starting curve.
The other six have cyclic kernel of order four, each with a unique intermediate kernel.
At initial invariant zero the level-four polynomial is
$(Z^2-2835810000Z+6549518250000)^3$. Its two distinct roots are
$1417905000\pm818626500\sqrt3$, each of multiplicity three; each generates
$\mathbb Q(\sqrt3)$.

Use the monic integral level-two modular equation $\Phi_2$ and the complex cyclic-isogeny
product description of modular polynomials. Specifically, work at a transcendental
initial invariant so that specialization in that coordinate is injective, and identify
its four-torsion with two copies of the integers modulo four. The level-two roots are
indexed by order-two kernels; over each such root one takes the quotients whose kernels
pull back to an order-four subgroup containing it. The level-four roots are indexed by
cyclic order-four kernels. Quotient by the full two-torsion returns an isomorphic curve.
These are the geometric inputs; the classification of the chains, resultant identity and
specialized factorization are proved. No distinctness is assumed at the special fiber.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31, §6, Theorem 6.1 and Example 6.2, pp. 88–90; §10, the isogeny correspondence,
pp. 105–106. The elimination and the calculation over zero are deductions. -/
public theorem level_four_modular_resultant_and_zero_fiber (N : ModularPolynomialData 4)
    (ι : ℤ[X] →+* ℂ) (injective : Function.Injective ι) :
    let P (R : Type) [CommRing R] (x : R) : R[X] :=
      X ^ 3 + C (-x ^ 2 + 1488 * x - 162000) * X ^ 2 +
          C (1488 * x ^ 2 + 40773375 * x + 8748000000) * X +
        C (x ^ 3 - 162000 * x ^ 2 + 8748000000 * x - 157464000000000)
    let T := ZMod 4 × ZMod 4
    let line : Fin 3 → T := ![(2, 0), (0, 2), (2, 2)]
    let E : Finset T := {(0, 0), (2, 0), (0, 2), (2, 2)}
    let sub (H : Finset T) : Prop := H.card = 4 ∧ 0 ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H
    let good4 := univ.filter (fun H : Finset T => sub H ∧ H ≠ E)
    let aboveLine (i : Fin 3) := univ.filter (fun H : Finset T => sub H ∧ line i ∈ H)
    let Q : ℤ[X] := X ^ 2 - C 2835810000 * X + C 6549518250000
    let z₁ : ℂ := 1417905000 + 818626500 * (Real.sqrt 3 : ℂ)
    let z₂ : ℂ := 1417905000 - 818626500 * (Real.sqrt 3 : ℂ)
    ∀ y : Fin 3 → ℂ,
      ∀ j : Finset T → ℂ,
        j E = ι X →
          P ℂ (ι X) = (∏ i : Fin 3, (X - C (y i))) →
            (∀ i, P ℂ (y i) = ∏ H ∈ aboveLine i, (X - C (j H))) →
              N.Φ.map ι = (∏ H ∈ good4, (X - C (j H))) →
                good4.card = 6 ∧
                  (∀ i, (aboveLine i).card = 3) ∧
                    (∀ H ∈ good4, ∃! i : Fin 3, line i ∈ H) ∧
                      (P (ℤ[X][X]) (C X)).resultant (P (ℤ[X][X]) X) 3 3 =
                          (X - C X) ^ 3 * N.Φ ∧
                        N.Φ.map (evalRingHom 0) = Q ^ 3 ∧
                          z₁ ≠ z₂ ∧
                            ((N.Φ.map (evalRingHom 0)).map (Int.castRingHom ℂ)).roots =
                                { z₁, z₁, z₁, z₂, z₂, z₂ } ∧
                              (IntermediateField.adjoin ℚ { z₁ }) =
                                  IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)} ∧
                                (IntermediateField.adjoin ℚ { z₂ }) =
                                  IntermediateField.adjoin ℚ {(Real.sqrt 3 : ℂ)} := by
  classical
  intro P tors line E sub good4 aboveLine Q z₁ z₂ y j hf h2 hn h4
  have generic := composition ι injective N.Φ j y hf h2 hn h4
  have special := fiberZero N.Φ generic
  obtain ⟨factor, ne, fp, fm⟩ := rootsData
  refine ⟨?_, ?_, ?_, generic, special, ne, ?_, fp, fm⟩
  · change allCyclic.card = 6
    rw [allEq,
      card_image_of_injective _
        (by decide +kernel :
          Function.Injective (fun ij : Fin 3 × Fin 2 => cyc (gen ij.1 ij.2)))]
    decide
  · intro i; change (above i).card = 3; rw [aboveEq]
    exact
      (by decide +kernel :
          ∀ i : Fin 3, ({killed, cyc (gen i 0), cyc (gen i 1)} : Finset _).card = 3)
        i
  · intro H mem; change H ∈ allCyclic at mem; rw [allEq, mem_image] at mem
    obtain ⟨⟨i, b⟩, -, rfl⟩ := mem
    exact
      (by unfold ExistsUnique; decide +kernel :
          ∀ i b, ∃! l : Fin 3, lines l ∈ cyc (gen i b))
        i b
  · rw [special, Polynomial.map_pow, factor, mul_pow,
      roots_mul
        (by
          exact
            mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
              (pow_ne_zero _ (X_sub_C_ne_zero _)))]
    rw [roots_pow, roots_pow, roots_X_sub_C, roots_X_sub_C]; rfl


end ModularCurve
