/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Div
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! # Partial frame spectra and eigenspace projection energies

Weak interlacing supplies nonnegative weights in a partial fraction decomposition.
The matrix determinant lemma identifies the weight at each distinct old eigenvalue
with the energy in its whole eigenspace. Iterating gives every partial frame operator,
including rank-deficient intermediate stages.
-/

public noncomputable section
namespace Matrix.FrameEigensteps
open Matrix Polynomial Finset Complex
open scoped Polynomial Matrix BigOperators ComplexConjugate ComplexOrder

private abbrev lin (t : ℝ) : ℝ[X] := X - C t

private def poly {m} (a : Fin m → ℝ) : ℝ[X] := ∏ i, lin (a i)

private def cofactorPoly {m} (a : Fin m → ℝ) (i : Fin m) : ℝ[X] := ∏ j,
  if j = i then 1 else lin (a j)

private def corr {m} (a w : Fin m → ℝ) := ∑ i, C (w i) * cofactorPoly a i

private abbrev tail {m α} (a : Fin (m + 1) → α) := a ∘ Fin.succ

private lemma poly_cons {m} (a : Fin (m + 1) → ℝ) : poly a = lin (a 0) * poly (tail a) :=
  Fin.prod_univ_succ _

private lemma corr_cons {m} (a w : Fin (m + 1) → ℝ) :
    corr a w = C (w 0) * poly (tail a) + lin (a 0) * corr (tail a) (tail w) := by
  have z : cofactorPoly a 0 = poly (tail a) := by
    simp [cofactorPoly, poly, Fin.prod_univ_succ, tail]
  have t (i : Fin m) : cofactorPoly a i.succ = lin (a 0) * cofactorPoly (tail a) i := by
    simp [cofactorPoly, Fin.prod_univ_succ, tail, Ne.symm (Fin.succ_ne_zero i)]
  unfold corr; rw [Fin.sum_univ_succ, z, mul_sum]; congr 1; apply sum_congr rfl; intro i _; rw [t]
  change _ = lin (a 0) * (C (w i.succ) * cofactorPoly (tail a) i); ring

private lemma corr_mix {m} (a u v : Fin m → ℝ) (s t : ℝ) :
    corr a (fun i ↦ s * u i + t * v i) = C s * corr a u + C t * corr a v := by
  unfold corr; rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro i _
  rw [map_add, map_mul, map_mul]; ring

private def Inter {m} (a b : Fin m → ℝ) : Prop := (∀ i, a i ≤ b i) ∧ ∀ i j, i < j → b j ≤ a i

private def skip {n} : Fin (n + 1) → Fin (n + 2) := Fin.cases 0 (fun i ↦ i.succ.succ)

private lemma skip_le {n} (i : Fin (n + 1)) : skip i ≤ i.succ := by
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [skip]

private lemma strict_skip {n} : StrictMono (@skip n) := by
  intro i j; refine Fin.cases ?_ ?_ i <;> intro a
  · refine Fin.cases ?_ ?_ j a
    · simp
    · intro b _; simp [skip]
  · intro h; refine Fin.cases ?_ ?_ j h
    · simp
    · intro b ab; simp only [skip, Fin.cases_succ]; exact Fin.succ_lt_succ_iff.mpr ab

-- Remove the second new root B between the first two old roots A and D. Since
-- X - B is a convex combination of X - A and X - D, combine two shorter interlacing
-- decompositions. When A = D, take coefficient zero instead of dividing by A - D.
private lemma positive_weights {m} (a b : Fin m → ℝ) (h : Inter a b) :
    ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧ poly b = poly a - corr a w := by
  induction m with
  | zero => exact ⟨fun _ ↦ 0, by simp, by simp [poly, corr]⟩
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun i ↦ b i - a i, fun i ↦ sub_nonneg.mpr (h.1 i), ?_⟩
      simp [poly, corr, cofactorPoly, lin]
    | succ n =>
      let a₁ := tail a; let a₀ := a ∘ skip; let b' := b ∘ skip
      have ha (i j : Fin (n + 2)) (ij : i ≤ j) : a j ≤ a i := by
        rcases eq_or_lt_of_le ij with e | e
        · subst j; rfl
        · exact (h.1 j).trans (h.2 i j e)
      have low : Inter a₁ b' := by
        refine ⟨fun i ↦ (ha _ _ (skip_le i)).trans (h.1 _), ?_⟩
        intro i j ij; apply h.2; refine Fin.cases ?_ ?_ j ij
        · intro hj; exact (Fin.not_lt_zero _ hj).elim
        · intro k hij; change i.succ < k.succ.succ; exact Fin.succ_lt_succ_iff.mpr hij
      have high : Inter a₀ b' := ⟨fun i ↦ h.1 _, fun _ _ ij ↦ h.2 _ _ (strict_skip ij)⟩
      obtain ⟨v, vpos, ve⟩ := ih a₁ b' low; obtain ⟨u, upos, ue⟩ := ih a₀ b' high
      have lo := h.1 (0:Fin (n + 1)).succ
      have hi := h.2 0 (0:Fin (n + 1)).succ (by change (0 : ℕ) < 0 + 1; omega)
      let A := a 0; let D := a (0:Fin (n + 1)).succ; let B := b (0:Fin (n + 1)).succ
      obtain ⟨t, tpos, tle, bt⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ B = t * A + (1 - t) * D := by
        by_cases eq : A = D
        · exact ⟨0, le_rfl, zero_le_one, by dsimp [A, B, D] at *; linarith⟩
        · have gt : 0 < A - D := by change D ≤ B at lo; change B ≤ A at hi; grind
          refine ⟨(B - D) / (A - D), div_nonneg (sub_nonneg.mpr lo) gt.le,
            (div_le_one gt).mpr (by linarith), ?_⟩; field_simp; ring
      let w : Fin (n + 2) → ℝ := Fin.cons ((1 - t) * u 0) (Fin.cons (t * v 0) (fun i ↦
        t * v i.succ + (1 - t) * u i.succ))
      refine ⟨w, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i <;>
          simp only [w, Fin.cons_zero, Fin.cons_succ]
        · exact mul_nonneg (sub_nonneg.mpr tle) (upos _)
        · exact mul_nonneg tpos (vpos _)
        · exact add_nonneg (mul_nonneg tpos (vpos _)) (mul_nonneg (sub_nonneg.mpr tle) (upos _))
      have fA : lin B = C t * lin A + C (1 - t) * lin D := by
        rw [bt]; simp only [lin, map_add, map_mul, map_sub, map_one]; ring
      have qb : poly b = lin B * poly b' := by
        rw [poly_cons b, poly_cons (tail b), poly_cons b']
        change lin (b 0) * (lin B * poly (tail (tail b))) =
          lin B * (lin (b 0) * poly (tail (tail b))); ring
      rw [qb, fA]; have mix : (C t * lin A + C (1 - t) * lin D) * poly b' = C t * lin A *
        (poly a₁ - corr a₁ v) + C (1 - t) * lin D * (poly a₀ - corr a₀ u) := by
        rw [← ve, ← ue]; ring
      rw [mix, poly_cons a₁, poly_cons a₀, corr_cons a₁ v, corr_cons a₀ u, poly_cons a,
        poly_cons (tail a), corr_cons a w, corr_cons (tail a) (tail w)]
      change _ = lin A * (lin D * poly (tail (tail a))) - (C ((1 - t) * u 0) * poly
        (tail a) + lin A * (C (t * v 0) * poly (tail (tail a)) + lin D * corr (tail (tail a))
        (fun i ↦ t * v i.succ + (1 - t) * u i.succ)))
      rw [corr_mix, poly_cons (tail a)]; simp only [map_mul, map_sub, map_one]
      change _ = lin A * (lin D * poly (tail (tail a))) - ((1 - C t) * C (u 0) * (lin D * poly
        (tail (tail a))) + lin A * (C t * C (v 0) * poly (tail (tail a)) + lin D * (C t * corr
        (tail (tail a)) (tail v) + (1 - C t) * corr (tail (tail a)) (tail u))))
      change C t * lin A * (lin D * poly (tail (tail a)) - (C (v 0) * poly (tail
        (tail a)) + lin D * corr (tail (tail a)) (tail v))) + (1 - C t) * lin D * (lin A * poly
        (tail (tail a)) - (C (u 0) * poly (tail (tail a)) + lin A * corr (tail (tail a))
        (tail u))) = _
      ring

private abbrev vals {m} (a : Fin m → ℝ) := univ.image a

private abbrev distinctP (T : Finset ℝ) : ℝ[X] := ∏ θ ∈ T, lin θ

private abbrev fiber {m} (a w : Fin m → ℝ) (θ : ℝ) := ∑ i ∈ univ.filter (fun i ↦ a i = θ), w i

private lemma mon {m} (a : Fin m → ℝ) : (poly a).Monic := monic_prod_of_monic _ _ (fun i _ ↦
  monic_X_sub_C (a i))

private lemma cofactor_eq {m} (a : Fin m → ℝ) (i : Fin m) :
    cofactorPoly a i = ∏ j ∈ univ.erase i, lin (a j) := by
  unfold cofactorPoly; rw [← prod_erase_mul _ _ (mem_univ i)]; simp only [ite_true, mul_one]
  apply prod_congr rfl; intro j hj; rw [ite_eq_right (mem_erase.mp hj).1]

private lemma lin_mul {m} (a : Fin m → ℝ) (i : Fin m) : lin (a i) * cofactorPoly a i = poly a := by
  rw [cofactor_eq, mul_comm, prod_erase_mul _ _ (mem_univ i)]; rfl

private lemma mem_vals {m} (a : Fin m → ℝ) (x) : x ∈ vals a ↔ (poly a).eval x = 0 := by
  simp only [vals, mem_image, mem_univ, true_and, poly, eval_prod, lin, eval_sub, eval_X, eval_C,
    prod_eq_zero_iff, sub_eq_zero]; exact exists_congr (fun i ↦ eq_comm)

private lemma vals_eq {m} {a b : Fin m → ℝ} (e : poly a = poly b) : vals a = vals b := by
  ext x; rw [mem_vals, mem_vals, e]

-- Each full product has all multiplicities, whereas distinctP has each root just once.
-- Multiplying by distinctP permits exact polynomial division even at repeated roots.
private lemma weight_clear {m} (a w : Fin m → ℝ) :
    (poly a - corr a w) * distinctP (vals a) = poly a * (distinctP (vals a)-∑ θ ∈ vals a,
      C (fiber a w θ) * distinctP ((vals a).erase θ)) := by
  rw [sub_mul, mul_sub]; congr 1
  have key (i : Fin m) : cofactorPoly a i * distinctP (vals a) = poly a * distinctP ((vals a).erase
    (a i)) := by
    have mem : a i ∈ vals a := mem_image_of_mem _ (mem_univ _)
    change _ * (∏ x ∈ vals a, lin x) = _; rw [← prod_erase_mul _ _ mem, ← lin_mul a i]; ring
  unfold corr; rw [sum_mul, mul_sum, ← sum_fiberwise_of_maps_to (g := a) (t := vals a) (fun i _ ↦
    mem_image_of_mem _ (mem_univ i))]; apply sum_congr rfl; intro θ _
  simp only [fiber, map_sum, sum_mul, mul_sum]; apply sum_congr rfl; intro i hi
  rw [mul_assoc, key, (mem_filter.mp hi).2]; ring

private lemma read_weight {m} (a w : Fin m → ℝ) (θ : ℝ) (mem : θ ∈ vals a) :
    -(((poly a - corr a w) * distinctP (vals a) /ₘ poly a).eval θ) / (distinctP
      ((vals a).erase θ)).eval θ = fiber a w θ := by
  rw [weight_clear, mul_divByMonic_cancel_left _ (mon a), eval_sub, eval_finsetSum]
  have eq : (distinctP (vals a)).eval θ = 0 := by rw [eval_prod]; apply prod_eq_zero mem; simp [lin]
  have nz : (distinctP ((vals a).erase θ)).eval θ ≠ 0 := by
    rw [eval_prod]; apply prod_ne_zero_iff.mpr; intro t ht
    simpa [lin, sub_ne_zero] using (mem_erase.mp ht).1.symm
  rw [eq, sum_eq_single θ]; · simp only [eval_mul, eval_C, zero_sub, neg_neg]; field_simp
  · intro b hb ne; rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨ne.symm,
      mem⟩) (by simp [lin]), mul_zero]
  · exact fun hn ↦ (hn mem).elim

/-- **Residue weight of a prescribed spectral transition.** For $a,b\in\mathbb R^m$ and real
$\theta$, let $T$ be the set of entries of $a$, let $p=\prod_i(X-a_i)$, $q=\prod_i(X-b_i)$ and
$D=\prod_{t\in T}(X-t)$, and let $H$ be the quotient of $qD$ by the monic polynomial $p$, with
the remainder discarded. The value is $-H(\theta)/\prod_{t\in T,\,t\ne\theta}(\theta-t)$.

Source: J. Cahill, M. Fickus, D. G. Mixon, M. J. Poteet and N. K. Strawn, *Constructing
finite frames of a given spectrum and set of lengths*, Appl. Comput. Harmon. Anal. 35
(2013), no. 1, 52–73, DOI: 10.1016/j.acha.2012.08.001, read in
[arXiv:1106.0921v1](https://arxiv.org/pdf/1106.0921v1), Theorem 2, (6)–(7), p. 4. There the
squared norm of the projection of the next vector onto each eigenspace is prescribed as minus
the limit at $\theta$ of $(x-\theta)$ times the next row's polynomial (6) divided by the current
row's. When $b$ weakly interlaces $a$, $p$ divides $qD$, and at an entry $\theta$ of $a$ this
value is that negative limit. This polynomial-division form of the limit in (7) is defined
here. -/
@[expose] def residueWeight {m} (a b : Fin m → ℝ) (θ : ℝ) : ℝ := by
  let T := univ.image a
  let p : ℝ[X] := ∏ i, (X - C (a i))
  let q : ℝ[X] := ∏ i, (X - C (b i))
  exact - (((q * (∏ t ∈ T, (X - C t))) /ₘ p).eval θ) / ((∏ t ∈ T.erase θ, (X - C t : ℝ[X])).eval θ)

private lemma weight_of_cert {m} {a b w : Fin m → ℝ} (e : poly b = poly a - corr a w)
    {θ} (mem : θ ∈ vals a) : residueWeight a b θ = fiber a w θ := by
  change - ((poly b * distinctP (vals a) /ₘ poly a).eval θ) / _ = _; rw [e]
  exact read_weight a w θ mem

private lemma equiv_weights {m} {a s b : Fin m → ℝ} (h : Inter a b) (same : poly s = poly a)
    (w : Fin m → ℝ) :
    poly s - corr s w = poly b ↔ ∀ θ ∈ vals a, fiber s w θ = residueWeight a b θ := by
  have vs := vals_eq same
  obtain ⟨v, _, hv⟩ := positive_weights a b h
  constructor
  · intro eq θ mem; have e := read_weight s w θ (vs.symm ▸ mem); rw [eq, vs, same] at e
    exact e.symm
  · intro masses; apply mul_right_cancel₀ (show distinctP (vals a) ≠ 0 from prod_ne_zero_iff.mpr
      (fun t _ ↦ (monic_X_sub_C t).ne_zero))
    calc
      _ = (poly s - corr s w) * distinctP (vals s) := by rw [vs]
      _ = _ := weight_clear s w
      _ = poly a * (distinctP (vals a)-∑ θ ∈ vals a,
        C (fiber a v θ) * distinctP ((vals a).erase θ)) := by
        rw [vs, same]; congr 2; apply sum_congr rfl; intro θ mem
        rw [masses _ mem, weight_of_cert hv mem]
      _ = _ := by rw [← weight_clear, hv]

private abbrev sq {m} (v : Fin m → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

private abbrev outer {m} (v : Fin m → ℂ) := vecMulVec v (star v)

private abbrev U {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) : Matrix (Fin m)
  (Fin m) ℂ := h.eigenvectorUnitary

private abbrev coord {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (v : Fin m → ℂ) :=
  (U h)ᴴ *ᵥ v

private lemma poly_next {m} (a : Fin m → ℝ) : (poly a).nextCoeff = -∑ i, a i := by
  induction m with
  | zero => simp [poly, Polynomial.nextCoeff]
  | succ m ih => rw [poly_cons, (monic_X_sub_C (a 0)).nextCoeff_mul (mon _), nextCoeff_X_sub_C, ih,
    Fin.sum_univ_succ]; simp only [tail, Function.comp_apply]; ring

private lemma map_poly {m} (a : Fin m → ℝ) : (poly a).map ofRealHom = ∏ i, (X - C (a i : ℂ)) := by
  simp [poly, lin, Polynomial.map_prod]

private lemma char_of {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) : A.charpoly =
  (poly h.eigenvalues).map ofRealHom := by rw [h.charpoly_eq, map_poly]; rfl

private lemma diagChar {m} (s : Fin m → ℝ) (v : Fin m → ℂ) :
    (diagonal (fun i ↦ (s i : ℂ)) + outer v).charpoly = (poly s - corr s (fun i ↦ normSq
      (v i))).map ofRealHom := by
  let d (i : Fin m) : ℂ[X] := X - C (s i : ℂ)
  have mat : (diagonal (fun i ↦ (s i : ℂ)) + outer v).charmatrix =
      diagonal d + vecMulVec (fun i ↦ -C (v i)) (fun i ↦ C (conj (v i))) := by
    apply Matrix.ext; intro i j; by_cases e : i = j
    · subst j; rw [charmatrix_apply_eq]; simp [d, outer, vecMulVec, diagonal]; ring
    · rw [charmatrix_apply_ne _ _ _ e]; simp [d, outer, vecMulVec, diagonal, e]
  rw [charpoly, mat, det_add_vecMulVec, det_diagonal, adjugate_diagonal, Polynomial.map_sub,
    map_poly]; change _ = _ - (corr s _).map ofRealHom
  unfold corr; rw [Polynomial.map_sum]
  simp only [d, dotProduct, mulVec_diagonal, sub_eq_add_neg, ← sum_neg_distrib]; congr 1
  apply sum_congr rfl; intro i _; rw [cofactor_eq, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_prod]; simp only [lin, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  change _ = -(C ((normSq (v i) : ℝ) : ℂ) * ∏ j ∈ univ.erase i, (X - C (s j : ℂ)))
  rw [← Complex.mul_conj, map_mul]; simp only [sub_eq_add_neg]; ring

-- Rotate to eigenvector coordinates. The determinant lemma and diagonal adjugate
-- produce the sum of deleted-factor products, including repeated old roots.
private lemma update_char {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (v : Fin m → ℂ) :
    (A + outer v).charpoly = (poly h.eigenvalues - corr h.eigenvalues (fun i ↦ normSq
      (coord h v i))).map ofRealHom := by
  let u := U h
  have uinv : u * uᴴ = 1 := h.eigenvectorUnitary.2.2
  have e : uᴴ * A * u = diagonal (fun i ↦ (h.eigenvalues i : ℂ)) := by
    have ed := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at ed; convert ed using 1; rfl
  have cov : uᴴ * outer v * u = outer (coord h v) := by
    rw [outer, mul_vecMulVec, vecMulVec_mul]; change vecMulVec _ _ = vecMulVec _ (star (uᴴ *ᵥ v))
    rw [star_mulVec, conjTranspose_conjTranspose]
  have us : (A + outer v).charpoly = (uᴴ * (A + outer v) * u).charpoly := by
    rw [charpoly_mul_comm (uᴴ * (A + outer v)), ← Matrix.mul_assoc, uinv, Matrix.one_mul]
  rw [us, Matrix.mul_add, Matrix.add_mul, e, cov, diagChar]

/-- **Energy in a whole eigenspace.** For a Hermitian matrix $A$ with Hermitian proof $h$, a
vector $v$ and real $\theta$, this is the sum of the squared moduli of the coordinates of $v$
in the orthonormal eigenbasis `h.eigenvectorUnitary`, taken over all basis vectors whose
eigenvalue in `h.eigenvalues` equals $\theta$.

Source: J. Cahill, M. Fickus, D. G. Mixon, M. J. Poteet and N. K. Strawn, *Constructing
finite frames of a given spectrum and set of lengths*, Appl. Comput. Harmon. Anal. 35
(2013), no. 1, 52–73, DOI: 10.1016/j.acha.2012.08.001, read in
[arXiv:1106.0921v1](https://arxiv.org/pdf/1106.0921v1), Theorem 2, (7), p. 4, and
Theorem 4, p. 5, where the corresponding quantity is the squared norm of the orthogonal
projection of the vector onto the $\theta$-eigenspace. -/
@[expose] def projectionEnergy {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (v : Fin m
  → ℂ) (θ : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i ↦ h.eigenvalues i = θ),
    normSq (((h.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ v) i)

private lemma step_iff {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (a b : Fin m → ℝ)
    (inter : Inter a b) (base : A.charpoly = (poly a).map ofRealHom) (v : Fin m → ℂ) :
    (A + outer v).charpoly = (poly b).map ofRealHom ↔ ∀ θ ∈ vals a,
      projectionEnergy h v θ = residueWeight a b θ := by
  have inj := Polynomial.map_injective ofRealHom ofReal_injective
  have same := inj ((char_of h).symm.trans base)
  rw [update_char, inj.eq_iff]; exact equiv_weights inter same _

private lemma trace_matches {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (a : Fin m → ℝ)
    (base : A.charpoly = (poly a).map ofRealHom) : A.trace = (∑ i, a i : ℝ) := by
  have same := Polynomial.map_injective ofRealHom ofReal_injective ((char_of h).symm.trans base)
  have eq := congrArg Polynomial.nextCoeff same; rw [poly_next, poly_next, neg_inj] at eq
  rw [h.trace_eq_sum_eigenvalues, ←eq]; push_cast; rfl

private lemma length_step {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (a b : Fin m → ℝ)
  (v : Fin m → ℂ)
    (e : A.charpoly = (poly a).map ofRealHom) (f : (A + outer v).charpoly =
      (poly b).map ofRealHom) :
    sq v = (∑ i, b i) - (∑ i, a i) := by
  have t := trace_matches (h.add (posSemidef_vecMulVec_self_star v).isHermitian) b f
  rw [trace_add, trace_matches h a e] at t; have trv : (outer v).trace = ((sq v : ℝ) : ℂ) := by
    simp [trace, diag, outer, vecMulVec, Complex.mul_conj, sq]
  rw [trv, ←Complex.ofReal_add] at t; exact eq_sub_of_add_eq' (Complex.ofReal_injective t)

-- Place the entire nonnegative weight on one basis vector per eigenspace. This
-- constructs one vector; the energy criterion also covers every other direction.
private lemma step_exists {m} {A : Matrix (Fin m) (Fin m) ℂ} (h : A.IsHermitian) (a b : Fin m → ℝ)
    (inter : Inter a b) (base : A.charpoly = (poly a).map ofRealHom) :
    ∃ v : Fin m → ℂ, (A + outer v).charpoly = (poly b).map ofRealHom := by
  classical
  obtain ⟨w, pos, cert⟩ := positive_weights a b inter
  have eq := Polynomial.map_injective ofRealHom ofReal_injective ((char_of h).symm.trans base)
  have support := vals_eq eq
  let s := h.eigenvalues
  have rep (θ : ℝ) (mem : θ ∈ vals a) : ∃ i, s i = θ := by
    rw [← support] at mem; simpa [s] using mem
  let r (θ : ℝ) (mem : θ ∈ vals a) := Classical.choose (rep θ mem)
  have sel (θ) (mem) : s (r θ mem) = θ := Classical.choose_spec (rep θ mem)
  have inS (i) : s i ∈ vals a := support ▸ mem_image_of_mem s (mem_univ i)
  let z (i : Fin m) : ℂ := if i = r (s i) (inS i) then (Real.sqrt (fiber a w (s i)) : ℂ) else 0
  let v := U h *ᵥ z; refine ⟨v, (step_iff h a b inter base v).mpr ?_⟩
  have c : coord h v = z := by change (U h)ᴴ *ᵥ ((U h) *ᵥ z) = _; rw [mulVec_mulVec,
    show (U h)ᴴ * (U h) = 1 from h.eigenvectorUnitary.2.1, one_mulVec]
  intro θ mem; change fiber s (fun i ↦ normSq (coord h v i)) θ = _; rw [c, weight_of_cert cert mem]
  change (∑ i ∈ univ.filter (fun i ↦ s i = θ), normSq (z i)) = _
  rw [sum_eq_single (r θ mem)]
  · have sr := sel θ mem
    simp [z, sr, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (sum_nonneg (fun j _ ↦ pos j))]
  · intro i hi ne; have si := (mem_filter.mp hi).2; have er : r (s i) (inS i) = r θ mem := by
      subst θ; rfl
    simp [z, er, ne]
  · intro absent; exact False.elim (absent (mem_filter.mpr ⟨mem_univ _, sel θ mem⟩))

/-- **Admissible eigensteps for prescribed frame data.** For $\lambda\in\mathbb R^M$,
$\mu\in\mathbb R^N$ and a table with rows $a_0,\dots,a_N\in\mathbb R^M$, the predicate holds
when $\lambda$ and $\mu$ are nonincreasing and nonnegative, row $0$ is zero, row $N$ is
$\lambda$, each row interlaces the previous one from above ($a_{k-1,i}\le a_{k,i}$ for every
$i$, and $a_{k,j}\le a_{k-1,i}$ whenever $i<j$), and row $k$ sums to $\mu_1+\cdots+\mu_k$.
It follows that every row is nonincreasing. No positive lower frame bound is assumed.

Source: J. Cahill, M. Fickus, D. G. Mixon, M. J. Poteet and N. K. Strawn, *Constructing
finite frames of a given spectrum and set of lengths*, Appl. Comput. Harmon. Anal. 35
(2013), no. 1, 52–73, DOI: 10.1016/j.acha.2012.08.001, read in
[arXiv:1106.0921v1](https://arxiv.org/pdf/1106.0921v1), Definition 1 (i)–(iv), p. 3. -/
@[expose] def Admissible {m n : ℕ} (spec : Fin m → ℝ) (μ : Fin n → ℝ)
    (a : Fin (n + 1) → Fin m → ℝ) : Prop :=
  Antitone spec ∧ (∀ i, 0 ≤ spec i) ∧ Antitone μ ∧ (∀ i, 0 ≤ μ i) ∧
  a 0 = 0 ∧ a (Fin.last n) = spec ∧
  (∀ k : Fin n, (∀ i, a k.castSucc i ≤ a k.succ i) ∧ ∀ i j, i < j → a k.succ j ≤ a k.castSucc i) ∧
  ∀ k, (∑ i, a k i) = ∑ j : Fin n, if j.val < k.val then μ j else 0

/-- **Partial frame operator.** Sum $f_if_i^*$ over the first $k$ vectors of an ordered
complex vector family. With zero-based indices the summation condition is $i<k$; the
empty prefix gives the zero operator.

Source: J. Cahill, M. Fickus, D. G. Mixon, M. J. Poteet and N. K. Strawn, *Constructing
finite frames of a given spectrum and set of lengths*, Appl. Comput. Harmon. Anal. 35
(2013), no. 1, 52–73, DOI: 10.1016/j.acha.2012.08.001, read in
[arXiv:1106.0921v1](https://arxiv.org/pdf/1106.0921v1), the partial frame operators and
trace formula (5) immediately before Definition 1, p. 3. -/
@[expose] def partialOperator {m n} (f : Fin n → Fin m → ℂ) (k : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ i ∈ univ.filter (fun i : Fin n ↦ i.val < k), vecMulVec (f i) (star (f i))

private lemma opZero {m n} (f : Fin n → Fin m → ℂ) : partialOperator f 0 = 0 := by
  simp [partialOperator]

private lemma opHerm {m n} (f : Fin n → Fin m → ℂ) (k) : (partialOperator f k).IsHermitian := by
  unfold partialOperator IsHermitian; rw [conjTranspose_sum]; simp

private lemma opStep {m n} (f : Fin n → Fin m → ℂ) (i : Fin n) : partialOperator f (i.val + 1) =
  partialOperator f i.val + outer (f i) := by
  classical
  have seteq : univ.filter (fun j : Fin n ↦ j.val < i.val + 1) = insert i (univ.filter (fun j :
    Fin n ↦ j.val < i.val)) := by ext j; simp [Fin.ext_iff]; omega
  unfold partialOperator; rw [seteq, sum_insert (by simp), add_comm]

private lemma update_same {m n} (f : Fin n → Fin m → ℂ) (i : Fin n) (v : Fin m → ℂ) (k : ℕ) (hk :
  k ≤ i.val) :
    partialOperator (Function.update f i v) k = partialOperator f k := by
  unfold partialOperator; apply sum_congr rfl; intro j hj; have lt := (mem_filter.mp hj).2
  have ne : j ≠ i := fun eq ↦ by subst j; omega
  rw [Function.update_of_ne ne]

private lemma zeroPoly {m} (a : Fin m → ℝ) (az : a = 0) : (0 : Matrix (Fin m) (Fin m) ℂ).charpoly =
  (poly a).map ofRealHom := by
  subst a; rw [map_poly]; simp [charpoly_zero]

private lemma lenRealized {m n} {spec : Fin m → ℝ} {μ : Fin n → ℝ} {a : Fin (n + 1) → Fin m → ℝ}
    (H : Admissible spec μ a) (f : Fin n → Fin m → ℂ)
    (all : ∀ k : Fin (n + 1), (partialOperator f k.val).charpoly = (poly (a k)).map ofRealHom) (i :
      Fin n) : sq (f i) = μ i := by
  obtain ⟨_, _, _, _, _, _, _, tr⟩ := H
  have p := all i.castSucc; have q := all i.succ; rw [Fin.val_succ, opStep] at q
  have e := length_step (opHerm f i.val) (a i.castSucc) (a i.succ) (f i) p q
  rw [tr, tr] at e; rw [e, ← sum_sub_distrib]; rw [sum_eq_single i]
  · simp
  · intro j _ ne; have neq := Fin.val_ne_of_ne ne; simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | exact sub_self _ | omega
  · simp

/-- **All realizations of an eigenstep table.** Let $a$ be an admissible table for
$\lambda,\mu$ and let $f_1,\dots,f_N$ be complex vectors. Then each partial frame operator
$\sum_{i\le k}f_if_i^*$ has characteristic polynomial $\prod_i(X-a_{k,i})$ and each
$\|f_i\|^2$ equals $\mu_i$ if and only if, at each step $k<N$ and for each distinct entry
$\theta$ of row $k$, the eigenspace energy `projectionEnergy` of $f_{k+1}$ at $\theta$ for the
$k$th partial frame operator equals `residueWeight` of rows $k$ and $k+1$ at $\theta$.
That weight is built from the polynomials whose roots are the entries of rows $k$ and $k+1$.
This includes repeated roots, zero weights, and the step from the zero operator.

Source: J. Cahill, M. Fickus, D. G. Mixon, M. J. Poteet and N. K. Strawn, *Constructing
finite frames of a given spectrum and set of lengths*, Appl. Comput. Harmon. Anal. 35
(2013), no. 1, 52–73, DOI: 10.1016/j.acha.2012.08.001, read in
[arXiv:1106.0921v1](https://arxiv.org/pdf/1106.0921v1), Definition 1, p. 3, and Theorem 2,
(6)–(7), p. 4, where the rule is the negative limit (7) for the polynomials (6) of the table
rows. The unified step from row zero and empty sizes are derived here. -/
theorem realizes_iff {m n} {spec : Fin m → ℝ} {μ : Fin n → ℝ} {a : Fin (n + 1) → Fin m → ℝ}
    (H : Admissible spec μ a) (f : Fin n → Fin m → ℂ) :
    ((∀ k : Fin (n + 1), (partialOperator f k.val).charpoly = ∏ i, (X - C (a k i : ℂ))) ∧
      ∀ i, (∑ j, normSq (f i j)) = μ i) ↔
    ∀ i : Fin n, ∀ h : (partialOperator f i.val).IsHermitian, ∀ θ ∈ univ.image (a i.castSucc),
      projectionEnergy h (f i) θ = residueWeight (a i.castSucc) (a i.succ) θ := by
  have az := H.2.2.2.2.1; have inter := H.2.2.2.2.2.2.1
  simp_rw [← map_poly]; constructor
  · rintro ⟨all, _⟩ i h; apply (step_iff h _ _ (inter i) (all i.castSucc) _).mp
    rw [← opStep]; exact all i.succ
  · intro rule
    have all (k : Fin (n + 1)) :
        (partialOperator f k.val).charpoly = (poly (a k)).map ofRealHom := by
      induction k using Fin.induction with
      | zero => rw [Fin.val_zero, opZero]; exact zeroPoly _ az
      | succ i ih =>
        rw [Fin.val_succ, opStep]
        exact (step_iff (opHerm f _) _ _ (inter i) ih _).mpr (rule i _)
    exact ⟨all, lenRealized H f all⟩

/-- **Existence for every admissible eigenstep table.** There is a complex vector family
whose partial frame operators have all the prescribed spectra (with full multiplicities)
and whose vectors have the prescribed squared lengths. The final spectrum is the last row
of the given table. This assumes a table, not merely proposed lengths and final spectrum.

Source: J. Cahill, M. Fickus, D. G. Mixon, M. J. Poteet and N. K. Strawn, *Constructing
finite frames of a given spectrum and set of lengths*, Appl. Comput. Harmon. Anal. 35
(2013), no. 1, 52–73, DOI: 10.1016/j.acha.2012.08.001, read in
[arXiv:1106.0921v1](https://arxiv.org/pdf/1106.0921v1), Definition 1, p. 3, Theorem 2,
(6)–(7), and the following remark that Step B can always be completed, p. 4.
The empty sizes are proved here. -/
theorem exists_realization {m n} {spec : Fin m → ℝ} {μ : Fin n → ℝ} {a : Fin (n + 1) → Fin m → ℝ}
    (H : Admissible spec μ a) : ∃ f : Fin n → Fin m → ℂ,
      (∀ k : Fin (n + 1), (partialOperator f k.val).charpoly = ∏ i, (X - C (a k i : ℂ))) ∧
      ∀ i, (∑ j, normSq (f i j)) = μ i := by
  classical
  have az := H.2.2.2.2.1; have inter := H.2.2.2.2.2.2.1
  have initSeq (t : ℕ) (ht : t ≤ n) : ∃ f : Fin n → Fin m → ℂ, ∀ k : Fin (n + 1), k.val ≤ t →
      (partialOperator f k.val).charpoly = (poly (a k)).map ofRealHom := by
    induction t with
    | zero =>
      refine ⟨fun _ _ ↦ 0, ?_⟩; intro k hk
      have e : k = 0 := Fin.ext (by change k.val = 0; omega); subst k; rw [Fin.val_zero, opZero]
      exact zeroPoly _ az
    | succ t ih =>
      obtain ⟨f, all⟩ := ih (by omega); let i : Fin n := ⟨t, by omega⟩
      obtain ⟨v, step⟩ := step_exists (opHerm f t) _ _ (inter i) (all i.castSucc (le_refl t))
      refine ⟨Function.update f i v, ?_⟩; intro k hk; by_cases lt : k.val ≤ t
      · rw [update_same f i v _ lt]; exact all k lt
      · have e : k = i.succ := Fin.ext (by dsimp [i]; omega); subst k
        rw [Fin.val_succ, opStep, update_same f i v _ le_rfl, Function.update_self]; exact step
  obtain ⟨f, ok⟩ := initSeq n le_rfl; have all (k) := ok k (Nat.le_of_lt_succ k.isLt)
  exact ⟨f, fun k ↦ (all k).trans (map_poly _), lenRealized H f all⟩

end Matrix.FrameEigensteps
