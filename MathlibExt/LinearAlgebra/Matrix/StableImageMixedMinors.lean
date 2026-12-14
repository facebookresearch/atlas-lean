/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import MathlibExt.LinearAlgebra.FiniteDimensional.FittingDecomposition

/-!
# Stable-image determinant from mixed minors

For a rectangular pair the mixed minors record all coefficients of a determinant polynomial.
The index of its leading coefficient is the stable rank, which need not be the ordinary rank.
-/

namespace Matrix

open Finset Module Polynomial LinearMap
open Set.powersetCard

variable {K : Type*} {m n : ℕ}

/-- **Mixed minor sum.** For matrices $F,G$ of the same shape, sum the products of their
corresponding $k$ by $k$ minors over all choices of $k$ rows and $k$ columns, taken in
increasing order. At $k=0$ the unique empty minor contributes one.

Source: O. Knill, *Cauchy–Binet for pseudo-determinants*, Linear Algebra Appl. 459 (2014),
522–547, [DOI](https://doi.org/10.1016/j.laa.2014.07.013), read in
[arXiv:1306.0062v3](https://arxiv.org/pdf/1306.0062v3#page=16), Theorem 7, p. 16, uses
this sum at every index. The mixed sum over an arbitrary commutative ring is defined here. -/
@[expose] public noncomputable def mixedMinorSum [CommRing K] (F G : Matrix (Fin m) (Fin n) K)
    (k : ℕ) : K := ∑ s : Set.powersetCard (Fin n) k, ∑ i : Set.powersetCard (Fin m) k,
      compound k F i s * compound k G i s

namespace StableMinor

private abbrev Mat (R : Type*) (a b : ℕ) := Matrix (Fin a) (Fin b) R

private lemma principal [CommRing K] (M : Mat K n n) (k : ℕ) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard k,
      (M.submatrix (Subtype.val : s → _) Subtype.val).det) =
      ∑ s : Set.powersetCard (Fin n) k, compound k M s s := by
  classical
  rw [Finset.sum_subtype (p := fun s : Finset (Fin n) => s.card = k) _ (by simp) _]
  apply sum_congr rfl; intro s _
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  exact (det_submatrix_equiv_self e (M.submatrix (Subtype.val : s.val → _) Subtype.val)).symm

private lemma sum_mixed [CommRing K] (F G : Mat K m n) (k : ℕ) :
    (∑ s : Set.powersetCard (Fin n) k, compound k (Fᵀ * G) s s) = mixedMinorSum F G k := by
  rw [compound_mul]; apply sum_congr rfl; intro s _
  rw [Matrix.mul_apply]; apply sum_congr rfl; intro i _
  congr 1; apply det_transpose (F.submatrix (ofFinEmbEquiv.symm i) (ofFinEmbEquiv.symm s))

private lemma signed [CommRing K] (F G : Mat K m n) {k : ℕ} (hk : k ≤ n) :
    (Fᵀ * G).charpoly.coeff (n - k) = (-1) ^ k * mixedMinorSum F G k := by
  simpa only [Fintype.card_fin, principal, sum_mixed] using
    (Fᵀ * G).charpoly_coeff_eq_sum_minors k (by simpa using hk)

private lemma beyond [CommRing K] (F G : Mat K m n) {k : ℕ} (hk : n < k) :
    mixedMinorSum F G k = 0 := by
  have : IsEmpty (Set.powersetCard (Fin n) k) := ⟨fun s => by
    have hh := Finset.card_le_univ s.val; rw [s.property, Fintype.card_fin] at hh; omega⟩
  simp [mixedMinorSum]

variable {V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma commute_pow (T : End K V) (k : ℕ) (x : V) : T ((T ^ k) x) = (T ^ k) (T x) := by
  have h := congrArg (fun f : End K V => f x) ((pow_succ' T k).symm.trans (pow_succ T k))
  exact h

private lemma stable_mem (T : End K V) (k : ℕ) : ∀ x ∈ range (T ^ k), T x ∈ range (T ^ k) := by
  rintro _ ⟨x, rfl⟩; exact ⟨T x, (commute_pow T k x).symm⟩

end StableMinor

/-- **Restriction to the stable image.** For $M$ of size $n$, this is the endomorphism induced
by $M$ on the range of $M^n$. Its determinant is the empty determinant one if that range is
zero. -/
public noncomputable def stableImageEnd [Field K] (M : Matrix (Fin n) (Fin n) K) :
    End K (range (M.toLin' ^ n)) := M.toLin'.restrict (StableMinor.stable_mem M.toLin' n)

namespace StableMinor

variable [Field K]

private lemma factor (M : Mat K n n) :
    let r := (M ^ n).rank
    M.charpoly = X ^ (n - r) * M.stableImageEnd.charpoly ∧ M.stableImageEnd.det ≠ 0 ∧
      r = finrank K (range (M.toLin'^n)) := by
  dsimp only
  let T := M.toLin'
  let U := ker (T ^ n); let W := range (T ^ n)
  have cmp : IsCompl U W := by
    simpa [U, W] using Module.End.isCompl_ker_pow_finrank_range_pow_finrank T
  have hu (x) (hx : x ∈ U) : T x ∈ U := by
    change (T ^ n) (T x) = 0; rw [← commute_pow]; change (T ^ n) x = 0 at hx; rw [hx, map_zero]
  let N := T.restrict hu
  let H := M.stableImageEnd
  have hR : (M ^ n).rank = finrank K W := by
    change finrank K (range ((M ^ n).toLin')) = finrank K (range (M.toLin'^n))
    rw [toLin'_pow]
  have hz : IsNilpotent N := by
    refine ⟨n, LinearMap.ext fun x => Subtype.ext ?_⟩; change ((N ^ n) x).val = 0
    rw [show N ^ n = (T ^ n).restrict _ from Module.End.pow_restrict _ _]; exact x.property
  have hn : H.det ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not]; apply bot_unique
    intro x h; change x = 0; apply Subtype.ext
    change H x = 0 at h
    have hx : T x.val = 0 := congrArg Subtype.val h
    have hU : x.val ∈ U := by
      have hker := Module.End.ker_pow_le_ker_pow_finrank T 1
      simpa [U] using hker (show x.val ∈ ker (T ^ 1) by simpa using hx)
    exact Submodule.disjoint_def.mp cmp.disjoint x.val hU x.property
  have hdim := Submodule.finrank_add_eq_of_isCompl cmp
  have hV : finrank K (Fin n → K) = n := by simp
  rw [hV] at hdim
  let e := Submodule.prodEquivOfIsCompl U W cmp
  have con : e.symm.conj T = N.prodMap H := by
    apply LinearMap.ext; rintro ⟨x, y⟩; apply e.injective
    change e (e.symm (T (e (x, y)))) = _
    rw [LinearEquiv.apply_symm_apply]
    change T (x.val + y.val) = T x.val + T y.val; exact map_add ..
  refine ⟨?_, hn, hR⟩
  rw [← M.charpoly_toLin', ← e.symm.charpoly_conj T, con, charpoly_prodMap,
    hz.charpoly_eq_X_pow_finrank, hR, show n - finrank K W = finrank K U by omega]

end StableMinor

open StableMinor

/-- **Coefficients of the mixed-minor determinant polynomial.** For any rectangular pair
$F,G$ of the same shape over a commutative ring, the coefficient of $t^k$ in $\det(I+tF^TG)$
is the sum of the products of the corresponding $k$ by $k$ minors of $F$ and $G$. Both sides
are zero above the smaller of the two matrix dimensions.

Source: O. Knill, *Cauchy–Binet for pseudo-determinants*, Linear Algebra Appl. 459 (2014),
522–547, [DOI](https://doi.org/10.1016/j.laa.2014.07.013), read in
[arXiv:1306.0062v3](https://arxiv.org/pdf/1306.0062v3#page=16), Theorem 7, p. 16. The
version over an arbitrary commutative ring is derived here. -/
public theorem coeff_det_one_add_eq_mixedMinorSum [CommRing K] (F G : Matrix (Fin m) (Fin n) K)
    (k : ℕ) : (det (1 + (X : K[X]) • (Fᵀ * G).map C)).coeff k = mixedMinorSum F G k := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, principal, sum_mixed]

/-- **Leading mixed minor and stable-image determinant.** For matrices $F,G$ with $n$ columns
and the same number of rows over a field, put $M=F^TG$ and $r=\operatorname{rank}(M^n)$.
The polynomial $\det(I+tM)$ has degree $r$. Its leading coefficient is
the determinant of $M$ restricted to $\operatorname{im}(M^n)$. Thus the mixed minor sum at
$r$ equals this nonzero determinant, and every mixed minor sum of larger size vanishes.
For a zero stable image the determinant and the mixed sum of size zero are both one.

Source: O. Knill, *Cauchy–Binet for pseudo-determinants*, Linear Algebra Appl. 459 (2014),
522–547, [DOI](https://doi.org/10.1016/j.laa.2014.07.013), read in
[arXiv:1306.0062v3](https://arxiv.org/pdf/1306.0062v3#page=3), Theorem 1, (2), p. 3, states this
for the pseudo-determinant with $k$ indexing the lowest-degree nonzero characteristic term
$p_k(-x)^{n-k}$, including the nilpotent case. The results there are stated over fields of
characteristic zero (remark G, p. 27). The stable-image formulation over an arbitrary field
is derived here. -/
public theorem mixedMinorSum_stableImage [Field K] (F G : Matrix (Fin m) (Fin n) K) :
    let M := Fᵀ * G
    let r := (M ^ n).rank
    let P := (1 + (X : K[X]) • M.map C).det
    mixedMinorSum F G r = M.stableImageEnd.det ∧ M.stableImageEnd.det ≠ 0 ∧
      (∀ k, r < k → mixedMinorSum F G k = 0) ∧ P.natDegree = r ∧
      P.leadingCoeff = M.stableImageEnd.det := by
  intro M r P
  obtain ⟨hfac, hn, hdim⟩ := factor M
  have hr : r ≤ n := by simpa [r] using (M ^ n).rank_le_card_width
  have hsg : (-1 : K) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  have htop : mixedMinorSum F G r = M.stableImageEnd.det := calc
    _ = (-1 : K) ^ r * M.charpoly.coeff (n - r) := by
      rw [show M.charpoly.coeff (n - r) = _ from signed F G hr, ← mul_assoc, hsg, one_mul]
    _ = (-1 : K) ^ r * M.stableImageEnd.charpoly.coeff 0 := by
      rw [hfac]; simp only [coeff_X_pow_mul', r, le_refl, ite_true, Nat.sub_self]
    _ = _ := by rw [LinearMap.det_eq_sign_charpoly_coeff, ← hdim]
  have high (k : ℕ) (hk : r < k) : mixedMinorSum F G k = 0 := by
    by_cases hkn : k ≤ n
    · have hs := signed F G hkn
      change M.charpoly.coeff (n - k) = _ at hs
      have hlt : ¬n - (M ^ n).rank ≤ n - k := by change ¬n - r ≤ n - k; omega
      rw [hfac, coeff_X_pow_mul', ite_eq_right hlt] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    · exact beyond F G (by omega)
  have coeff (k : ℕ) : P.coeff k = mixedMinorSum F G k := coeff_det_one_add_eq_mixedMinorSum F G k
  have hd : P.natDegree = r := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => (coeff k).trans (high k hk))
    (by rw [coeff, htop]; exact hn)
  refine ⟨htop, hn, high, hd, ?_⟩
  rw [leadingCoeff, hd, coeff, htop]

end Matrix
