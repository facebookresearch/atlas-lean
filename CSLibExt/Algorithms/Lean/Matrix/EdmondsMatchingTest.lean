/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatrix
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Edmonds' determinant criterion for bipartite matching

The two parts have `n` vertices *each*. A perfect matching pairs every column `j` with row
`σ j` for a permutation `σ`, and uses only edges. Each ordered row-column position has its own
indeterminate. We change coefficients in the integer Edmonds determinant, rather than defining
another symbolic matrix. A matching can be isolated by substituting its 0–1 permutation matrix;
without a matching, every term of the determinant expansion has a zero factor.

* Jack Edmonds, *Systems of Distinct Representatives and Linear Algebra*, J. Res. Nat. Bur.
  Standards B 71B (1967), §3 (p. 241) and §5, Theorem 1 and its proof (p. 242).
  <https://nvlpubs.nist.gov/nistpubs/jres/71B/jresv71Bn4p241_A1b.pdf>
* Anupam Gupta, *Advanced Algorithms*, CMU 15-850 (Fall 2020), ch. 8, Theorem 8.3, Definition
  8.5, Proposition 8.7, Algorithm 10 and Lemma 8.8 (pp. 80–82).
  <https://www.cs.cmu.edu/~15850/notes/cmu850-f20.pdf>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Matrix

open MvPolynomial

variable {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]

/-- The determinant of the integer Edmonds matrix with coefficients mapped to `R`. -/
noncomputable def edmondsDet (R : Type*) [CommRing R] : MvPolynomial (Fin n × Fin n) R :=
  MvPolynomial.map (Int.castRingHom R) (edmondsMatrix adj).det

/-- At integer coefficients this is the determinant of the original ATLAS matrix. -/
@[simp] theorem edmondsDet_int : edmondsDet adj ℤ = (edmondsMatrix adj).det := by
  simp [edmondsDet, MvPolynomial.map_id]

/-- Evaluating the symbolic determinant gives the determinant of the numerical biadjacency
matrix with the prescribed weights at its edges and zero at its nonedges. -/
theorem eval_edmondsDet {R : Type*} [CommRing R] (f : Fin n × Fin n → R) :
    eval f (edmondsDet adj R) =
      (_root_.Matrix.of fun i j => if adj i j then f (i, j) else 0).det := by
  unfold edmondsDet
  rw [eval_map]
  let φ := eval₂Hom (Int.castRingHom R) f
  change φ (edmondsMatrix adj).det = _
  rw [φ.map_det]
  congr 1
  ext i j
  by_cases h : adj i j <;> simp [φ, RingHom.mapMatrix_apply, edmondsMatrix, h]

/-- Edmonds' square-matrix criterion. The symbolic determinant is nonzero exactly when the
bipartite graph has a perfect matching. This holds in particular over any field and over `ℤ`. -/
theorem edmondsDet_ne_zero_iff (R : Type*) [CommRing R] [Nontrivial R] :
    edmondsDet adj R ≠ 0 ↔ ∃ σ : Equiv.Perm (Fin n), ∀ j, adj (σ j) j := by
  constructor
  · contrapose!
    intro h
    suffices hz : (edmondsMatrix adj).det = 0 by simp [edmondsDet, hz]
    rw [_root_.Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    obtain ⟨j, hj⟩ := h σ
    have hz : ∏ i, edmondsMatrix adj (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [edmondsMatrix, hj])
    rw [hz, smul_zero]
  · rintro ⟨σ, hσ⟩ hzero
    let f (p : Fin n × Fin n) : R := if p.1 = σ p.2 then 1 else 0
    let A := _root_.Matrix.of fun i j => if adj i j then f (i, j) else 0
    have hz : A.det = 0 := by rw [← eval_edmondsDet adj f, hzero, map_zero]
    have hone : A.submatrix σ id = 1 := by
      ext i j
      by_cases h : i = j
      · subst j; simp [A, f, hσ]
      · have hne := σ.injective.ne h
        simp [A, f, hne, h]
    have hz' : (A.submatrix σ id).det = 0 := by rw [_root_.Matrix.det_permute, hz, mul_zero]
    simp [hone] at hz'

/-- Without a perfect matching every numerical determinant is zero, for *every* substitution.
In particular there are no false positives for any choice of sampling set. -/
theorem evaluated_edmondsDet_eq_zero_of_no_matching {R : Type*} [CommRing R] [Nontrivial R]
    (h : ¬ ∃ σ : Equiv.Perm (Fin n), ∀ j, adj (σ j) j) (f : Fin n × Fin n → R) :
    (_root_.Matrix.of fun i j => if adj i j then f (i, j) else 0).det = 0 := by
  have hz : edmondsDet adj R = 0 := not_ne_iff.mp (h ∘ (edmondsDet_ne_zero_iff adj R).mp)
  rw [← eval_edmondsDet adj f, hz, map_zero]

/-- The fraction $\#\{w \in S^{n^2} : \det(\mathrm{adj}\ i\ j\ ?\ w(i,j) : 0) = 0\} / |S|^{n^2}$,
with each ordered pair $(i, j)$ given its coordinate of $w : \mathrm{Fin}(n \cdot n) \to R$ by
`finProdFinEquiv`, and $0$ for empty `S`. When `S` is nonempty it is the miss probability for
independent uniform weights. -/
noncomputable def edmondsSingularFraction {R : Type*} [CommRing R] (S : Finset R) : ℚ≥0 := by
  classical
  exact ((Fintype.piFinset fun _ : Fin (n * n) => S).filter fun w =>
    (_root_.Matrix.of fun i j => if adj i j then w (finProdFinEquiv (i, j)) else 0).det = 0).card /
    (S.card ^ (n * n) : ℚ≥0)

/-- The one-sided error bound with `n` vertices **per side**. Over an integral domain (e.g.
any field or `ℤ`), if there is a perfect matching, the probability of obtaining zero when
weights are drawn independently and uniformly from a nonempty finite `S` is at most `n / |S|`.
The totalized inequality also holds for an empty `S` without assigning it a uniform law. -/
theorem edmondsSingularFraction_le {R : Type*} [CommRing R] [IsDomain R] (S : Finset R)
    (hm : ∃ σ : Equiv.Perm (Fin n), ∀ j, adj (σ j) j) :
    edmondsSingularFraction adj S ≤ (n : ℚ≥0) / S.card := by
  classical
  let p := edmondsDet adj R
  let q := rename finProdFinEquiv p
  have hp : p ≠ 0 := (edmondsDet_ne_zero_iff adj R).mpr hm
  have hq : q ≠ 0 := fun h => hp <|
    rename_injective finProdFinEquiv finProdFinEquiv.injective (h.trans (map_zero _).symm)
  have degree : p.totalDegree ≤ (edmondsMatrix adj).det.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset ..)
  have basic := schwartz_zippel_totalDegree hq S
  simp only [q, eval_rename, p, eval_edmondsDet, Function.comp_apply] at basic
  refine basic.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (totalDegree_rename_le finProdFinEquiv p).trans
    (degree.trans (edmondsMatrix_det_totalDegree_le adj))

end Cslib.Algorithms.Lean.Matrix
