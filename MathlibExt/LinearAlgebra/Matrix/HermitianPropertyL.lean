/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.IsDiag
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur

/-!
# Property L for a pair of Hermitian matrices

The eigenvalues of a commuting Hermitian pencil can be labelled by fixed affine functions of
its parameter. Conversely, agreement with one such labelling at every real parameter forces
commutation. The labels need not be ordered and may cross; characteristic polynomials count
multiplicity even at crossings.

## Main results

* `Matrix.IsHermitian.commute_iff_propertyL`: the fixed-pairing criterion.
-/

public section

namespace Matrix

open Polynomial Complex Unitary
open scoped ComplexOrder

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem char_conj (u : unitaryGroup (Fin n) ℂ) (A : Mat n) :
    (conjStarAlgAut ℂ _ u A).charpoly = A.charpoly := by
  rw [conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self, one_mul]

private theorem trace_conjugate (u : unitaryGroup (Fin n) ℂ) (A : Mat n) :
    (conjStarAlgAut ℂ _ u A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

private theorem diagonal_roots (f : Fin n → ℂ) :
    (diagonal f).charpoly.roots = Finset.univ.val.map f := by
  rw [charpoly_diagonal]
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map f)

-- A Hermitian matrix whose diagonal lists all its eigenvalues is already diagonal. In fact
-- tr(H-D)²=0 for D=diag(H), since tr(H²)=tr(D²) and each cross term has trace tr(D²).
private theorem diagonal_rigidity (H : Mat n) (hh : H.IsHermitian)
    (hc : H.charpoly = (diagonal H.diag).charpoly) : H = diagonal H.diag := by
  let D := diagonal H.diag
  have hd : D.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ hh.apply i i
  have hs (M : Mat n) (hm : M.IsHermitian) :
      (M * M).trace = ∑ i, (hm.eigenvalues i : ℂ) ^ 2 := by
    let E := diagonal (fun i ↦ (hm.eigenvalues i : ℂ))
    let e := conjStarAlgAut ℂ _ hm.eigenvectorUnitary
    have he : M = e E := hm.spectral_theorem
    calc
      _ = (e (E * E)).trace := by rw [map_mul, ← he]
      _ = (E * E).trace := trace_conjugate _ _
      _ = _ := by simp [E, diagonal_mul_diagonal, trace_diagonal, sq]
  have hpow : (H * H).trace = (D * D).trace := by
    rw [hs H hh, hs D hd, (hh.eigenvalues_eq_eigenvalues_iff hd).mpr hc]
  have ht : (H * D).trace = (D * D).trace := by
    apply Finset.sum_congr rfl; intro i _
    change (H * diagonal H.diag) i i = (D * diagonal H.diag) i i
    rw [mul_diagonal, mul_diagonal]; simp [D]
  have hz : ((H-D)ᴴ * (H-D)).trace = 0 := by
    rw [conjTranspose_sub, hh.eq, hd.eq, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub,
      trace_sub, trace_mul_comm D H, hpow, ht]; ring
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hz)

private theorem real_diag (A : Mat n) (ha : A.IsHermitian) (i : Fin n) :
    ((A i i).re : ℂ) = A i i := Complex.conj_eq_iff_re.mp (ha.apply i i)

-- Fix the spectral variable x first. The characteristic determinant and the labelled product
-- are polynomials in the pencil parameter, so agreement at all real t extends to complex z.
private theorem extend_parameter (A B : Mat n) (a b : Fin n → ℝ)
    (h : ∀ t : ℝ, (A + (t : ℂ) • B).charpoly =
      ∏ i, (X - C ((a i : ℂ) + (t : ℂ) * b i))) (z : ℂ) :
    (A + z • B).charpoly = ∏ i, (X - C ((a i : ℂ) + z * b i)) := by
  apply Polynomial.funext; intro x
  let L := (diagonal (fun _ : Fin n ↦ C x) - (A.map C + (X : ℂ[X]) • B.map C)).det
  let R : ℂ[X] := ∏ i, (C x - (C (a i : ℂ) + X * C (b i : ℂ)))
  have hl (w : ℂ) : L.eval w = (A + w • B).charpoly.eval x := by
    rw [eval_charpoly]; dsimp only [L]; rw [← coe_evalRingHom, RingHom.map_det]; congr 1
    ext i j
    by_cases hij : i = j <;> simp [scalar_apply, hij, smul_eq_mul] <;> ring
  have hr (w : ℂ) : R.eval w = (∏ i, (X - C ((a i : ℂ) + w * b i))).eval x := by
    simp only [R, eval_prod, eval_sub, eval_add, eval_mul, eval_C, eval_X]
  have he : L = R := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩; change L.eval _ = R.eval _; rw [hl, hr, h]
  rw [← hl, ← hr, he]

private theorem pencil_normal (A B : Mat n) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hc : Commute A B) : IsStarNormal (A + I • B) := by
  have he : star (A + I • B) = A - I • B := by
    rw [star_add, star_smul, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq]
    simp [sub_eq_add_neg]
  have comm : A * (I • B) = (I • B) * A := by rw [mul_smul_comm, smul_mul_assoc, hc.eq]
  have alg (Y : Mat n) (hy : A * Y = Y * A) : (A-Y)*(A+Y) = (A+Y)*(A-Y) := by
    noncomm_ring [hy]
  refine ⟨?_⟩; change star _ * _ = _ * star _; rw [he]; exact alg _ comm

-- In any basis diagonalizing H+iK, both Hermitian parts are diagonal. This uses the reverse
-- off-diagonal entry as well as the forward one; no reality assumption on Hᵢⱼ or Kᵢⱼ is made.
private theorem split_diagonal (H K : Mat n) (hh : H.IsHermitian) (hk : K.IsHermitian)
    (d : Fin n → ℂ) (he : H + I • K = diagonal d) :
    H = diagonal H.diag ∧ K = diagonal K.diag := by
  have hs : H - I • K = star (diagonal d) := by
    have h := congrArg star he
    simpa only [star_add, star_smul, hh.isSelfAdjoint.star_eq, hk.isSelfAdjoint.star_eq,
      Complex.star_def, conj_I, neg_smul, ← sub_eq_add_neg] using h
  have off (i j : Fin n) (hne : i ≠ j) : H i j = 0 ∧ K i j = 0 := by
    have h₁ : H i j + I * K i j = 0 := by
      simpa [diagonal_apply, hne] using congrFun (congrFun he i) j
    have h₂ : H i j - I * K i j = 0 := by
      simpa [Matrix.star_apply, diagonal_apply, hne.symm] using congrFun (congrFun hs i) j
    have hH : H i j = 0 := by linear_combination (h₁ + h₂) / 2
    exact ⟨hH, (mul_eq_zero.mp (by simpa only [hH, zero_add] using h₁)).resolve_left I_ne_zero⟩
  exact ⟨(IsDiag.diagonal_diag (fun i j h ↦ (off i j h).1)).symm,
    (IsDiag.diagonal_diag (fun i j h ↦ (off i j h).2)).symm⟩

private theorem diagonal_char_map (u v : Fin n → ℂ) (h : (diagonal u).charpoly =
    (diagonal v).charpoly) (f : ℂ → ℂ) :
    (diagonal (f ∘ u)).charpoly = (diagonal (f ∘ v)).charpoly := by
  have hr : Finset.univ.val.map u = Finset.univ.val.map v := by
    rw [← diagonal_roots, ← diagonal_roots, h]
  simp only [charpoly_diagonal, Finset.prod_eq_multiset_prod, Function.comp_apply]
  simpa only [Multiset.map_map, Function.comp_def] using
    congrArg (fun s : Multiset ℂ ↦ (s.map fun z ↦ X - C (f z)).prod) hr

private theorem move_pencil (u : unitaryGroup (Fin n) ℂ) (A B : Mat n) (z : ℂ) :
    let e := conjStarAlgAut ℂ _ u
    (e A + z • e B).charpoly = (A + z • B).charpoly := by
  dsimp only; rw [← map_smul, ← map_add, char_conj]

private theorem commute_of_diagonal (H K : Mat n) (hH : H = diagonal H.diag)
    (hK : K = diagonal K.diag) : Commute H K := by
  calc
    H * K = diagonal H.diag * diagonal K.diag := congrArg₂ (· * ·) hH hK
    _ = diagonal K.diag * diagonal H.diag := commute_diagonal _ _
    _ = K * H := congrArg₂ (· * ·) hK.symm hH.symm

/-- **Real-parameter property L for Hermitian matrices.** Two complex Hermitian matrices $A,B$
of order $n$ commute if and only if there are fixed lists of their real eigenvalues
$a_1,\ldots,a_n$ and $b_1,\ldots,b_n$ for which, for every real $t$, the eigenvalues of $A+tB$ are
$a_1+tb_1,\ldots,a_n+tb_n$, counted with multiplicity. The same pairing works for every $t$.

Source: H. Wielandt, *Pairs of normal matrices with property L*, J. Res. Nat. Bur. Stand. 51
(1953), 89–90, [DOI](https://doi.org/10.6028/jres.051.011),
[publisher PDF](https://nvlpubs.nist.gov/nistpubs/jres/51/jresv51n2p89_A1b.pdf), p. 89.
Wielandt's opening paragraph (p. 89) notes that every commuting pair has property L, which gives
the forward direction, and recalls Wiegmann's theorem that normal matrices with property L
commute. This paper does not state the converse when only real pencil parameters are allowed. -/
theorem IsHermitian.commute_iff_propertyL {A B : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    Commute A B ↔ ∃ a b : Fin n → ℝ,
      A.charpoly = ∏ i, (X - C (a i : ℂ)) ∧ B.charpoly = ∏ i, (X - C (b i : ℂ)) ∧
        ∀ t : ℝ, (A + (t : ℂ) • B).charpoly = ∏ i, (X - C ((a i : ℂ) + (t : ℂ) * b i)) := by
  classical
  constructor
  · intro hc
    obtain ⟨P, hu, d, he⟩ := exists_unitary_diagonal_of_isStarNormal (pencil_normal A B ha hb hc)
    let u : unitaryGroup (Fin n) ℂ := ⟨P, hu⟩
    let e := conjStarAlgAut ℂ _ (star u)
    let H := e A
    let K := e B
    have hH : H.IsHermitian := ha.isSelfAdjoint.map e
    have hK : K.IsHermitian := hb.isSelfAdjoint.map e
    have hp : H + I • K = diagonal d := by
      change e A + I • e B = _
      rw [← map_smul, ← map_add]; simpa only [e, conjStarAlgAut_star_apply] using he
    obtain ⟨h₁, h₂⟩ := split_diagonal H K hH hK d hp
    let a i := (H i i).re
    let b i := (K i i).re
    have hA : H = diagonal (fun i ↦ (a i : ℂ)) := h₁.trans <| congrArg diagonal <|
      funext fun i ↦ (real_diag H hH i).symm
    have hB : K = diagonal (fun i ↦ (b i : ℂ)) := h₂.trans <| congrArg diagonal <|
      funext fun i ↦ (real_diag K hK i).symm
    refine ⟨a, b, ?_, ?_, fun t ↦ ?_⟩
    · rw [← char_conj (star u) A, show e A = _ from hA, charpoly_diagonal]
    · rw [← char_conj (star u) B, show e B = _ from hB, charpoly_diagonal]
    · rw [← move_pencil (star u), show e A = _ from hA, show e B = _ from hB,
        ← diagonal_smul, diagonal_add, charpoly_diagonal]; rfl
  · rintro ⟨a, b, ca, cb, hp⟩
    obtain ⟨u, T, ht, he⟩ := exists_unitaryGroup_isUpperTriangular (A + I • B)
    let e := conjStarAlgAut ℂ _ (star u)
    let H := e A
    let K := e B
    have hH : H.IsHermitian := ha.isSelfAdjoint.map e
    have hK : K.IsHermitian := hb.isSelfAdjoint.map e
    have heT : e (A + I • B) = T := by
      rw [he]; change conjStarAlgAut ℂ _ (star u) (conjStarAlgAut ℂ _ u T) = T
      rw [← conjStarAlgAut_mul_apply]; simp
    have hsum : H + I • K = T := by simpa only [map_add, map_smul] using heT
    let f i : ℂ := (a i : ℂ) + I * b i
    have htchar : (diagonal T.diag).charpoly = (diagonal f).charpoly := by
      calc
        _ = T.charpoly := by rw [charpoly_of_isUpperTriangular T ht, charpoly_diagonal]; rfl
        _ = (A + I • B).charpoly := by rw [← heT, char_conj]
        _ = _ := by rw [charpoly_diagonal]; exact extend_parameter A B a b hp I
    have parts (i : Fin n) : T i i = ((H i i).re : ℂ) + I * (K i i).re := by
      rw [real_diag H hH, real_diag K hK]; exact (congrFun (congrFun hsum i) i).symm
    have hreal (i : Fin n) : ((T i i).re : ℂ) = H i i := by rw [parts]; simp [real_diag H hH]
    have himag (i : Fin n) : ((T i i).im : ℂ) = K i i := by rw [parts]; simp [real_diag K hK]
    have hh : H.charpoly = (diagonal H.diag).charpoly := by
      have h := diagonal_char_map _ _ htchar (fun z ↦ (z.re : ℂ))
      have hleft : (fun z : ℂ ↦ (z.re : ℂ)) ∘ T.diag = H.diag := funext hreal
      have hright : (fun z : ℂ ↦ (z.re : ℂ)) ∘ f = fun i ↦ (a i : ℂ) := by ext i; simp [f]
      rw [hleft, hright] at h
      exact (char_conj _ A).trans ((ca.trans (charpoly_diagonal _).symm).trans h.symm)
    have hk : K.charpoly = (diagonal K.diag).charpoly := by
      have h := diagonal_char_map _ _ htchar (fun z ↦ (z.im : ℂ))
      have hleft : (fun z : ℂ ↦ (z.im : ℂ)) ∘ T.diag = K.diag := funext himag
      have hright : (fun z : ℂ ↦ (z.im : ℂ)) ∘ f = fun i ↦ (b i : ℂ) := by ext i; simp [f]
      rw [hleft, hright] at h
      exact (char_conj _ B).trans ((cb.trans (charpoly_diagonal _).symm).trans h.symm)
    have hc := commute_of_diagonal H K (diagonal_rigidity H hH hh) (diagonal_rigidity K hK hk)
    apply e.injective; change e (A * B) = e (B * A); rw [map_mul, map_mul]; exact hc.eq

end Matrix
