/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Projection

/-!
# Extremal ranks of Hermitian interpolants

The constraint fixes the action of a Hermitian solution on the range of the adjoint.
An adapted complement of that range yields two Hermitian completions of extremal rank.
-/

open LinearMap Submodule Module
open scoped ComplexOrder

namespace Matrix.HermitianInterpolation

variable {m n : ℕ}

private abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ
private noncomputable abbrev dim (S : Submodule ℂ (Fin n → ℂ)) := finrank ℂ S
private abbrev kerM (A : Mat m n) := LinearMap.ker A.mulVecLin
private abbrev ranM (A : Mat m n) := LinearMap.range A.mulVecLin

private lemma nullity (A : Mat m n) : A.rank + dim (kerM A) = n := by
  simpa only [Matrix.rank, dim, kerM, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    using A.mulVecLin.finrank_range_add_finrank_ker

-- Rank-nullity for the restriction of A to the range of B.
private lemma restricted {k : ℕ} (A : Mat m n) (B : Mat n k) :
    (A * B).rank + dim (ranM B ⊓ kerM A) = B.rank := by
  let S := ranM B
  have h := (A.mulVecLin.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict] at h
  have e : ((kerM A).comap S.subtype).map S.subtype = S ⊓ kerM A := by
    rw [map_comap_eq, range_subtype]
  change (A * B).rank + finrank ℂ ↥(S ⊓ kerM A) = B.rank
  rw [← e, Submodule.finrank_map_subtype_eq]
  change finrank ℂ (range (A * B).mulVecLin) + _ = _
  rw [mulVecLin_mul, LinearMap.range_comp]; exact h

private lemma bounds (A C : Mat m n) (Y : Mat n n) (hy : Y.IsHermitian) (ay : A * Y = C) :
    2 * C.rank ≤ Y.rank + (C * Aᴴ).rank ∧ Y.rank + A.rank ≤ n + C.rank := by
  have cr : (Y * Aᴴ).rank = C.rank := by rw [← hy.eq, ← conjTranspose_mul, rank_conjTranspose, ay]
  have hY := restricted Y Aᴴ
  have hC := restricted C Aᴴ
  have kl : kerM Y ≤ kerM C := by
    rw [← ay]; dsimp only [kerM]; rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp ..
  have mono := Submodule.finrank_mono (sup_le_sup_left kl (ranM Aᴴ))
  have dY := (ranM Aᴴ).finrank_sup_add_finrank_inf_eq (kerM Y)
  have dC := (ranM Aᴴ).finrank_sup_add_finrank_inf_eq (kerM C)
  have nY := nullity Y; have nC := nullity C
  have upper := rank_mul_ge A Y
  rw [ay, Fintype.card_fin] at upper
  dsimp only [dim] at *; omega

-- T supplies the free directions: complement R ∩ ker C inside ker C, then extend R
-- to a complement H of T in the entire domain.
private lemma complements (A C : Mat m n) :
    ∃ T H : Submodule ℂ (Fin n → ℂ), IsCompl H T ∧ ranM Aᴴ ≤ H ∧ T ≤ kerM C ∧
      (ranM Aᴴ ⊓ kerM C) ⊔ T = kerM C ∧ dim T + dim (ranM Aᴴ ⊓ kerM C) = dim (kerM C) := by
  let R := ranM Aᴴ; let L := kerM C
  obtain ⟨T, hd, hs⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : R ⊓ L ≤ L)
  have hl : T ≤ L := hs ▸ le_sup_right
  have dt : Disjoint R T := by
    rw [Submodule.disjoint_def] at hd ⊢; intro x hx ht; exact hd x ⟨hx, hl ht⟩ ht
  obtain ⟨H, rh, comp⟩ := dt.exists_isCompl
  refine ⟨T, H, comp, rh, hl, hs, ?_⟩
  have h := (R ⊓ L).finrank_sup_add_finrank_inf_eq T
  rw [hd.eq_bot, finrank_bot, add_zero, hs] at h
  change dim T + dim (R ⊓ L) = dim L; dsimp only [dim]; omega

private lemma projection_matrix {H T : Submodule ℂ (Fin n → ℂ)} (h : IsCompl H T) :
    ∃ Q : Mat n n, ranM Q = T ∧ kerM Q = H ∧ Q * Q = Q := by
  let q := T.projection H h.symm
  let Q := LinearMap.toMatrix' q
  have l : Q.mulVecLin = q := by rw [← Matrix.toLin'_apply']; exact Matrix.toLin'_toMatrix' _
  refine ⟨Q, ?_, ?_, ?_⟩
  · change range Q.mulVecLin = T; rw [l]; exact Submodule.range_projection h.symm
  · change ker Q.mulVecLin = H; rw [l]; exact Submodule.ker_projection h.symm
  · apply Matrix.toLin'.injective; change (Q * Q).mulVecLin = Q.mulVecLin
    rw [mulVecLin_mul, l]; exact Submodule.isIdempotentElem_projection h.symm

private lemma mul_zero_of_range_le {k : ℕ} {A : Mat m n} {B : Mat n k} (h : ranM B ≤ kerM A) :
    A * B = 0 := by
  apply Matrix.toLin'.injective; rw [map_zero]; change (A * B).mulVecLin = 0
  rw [mulVecLin_mul]; exact range_le_ker_iff.mp h

private lemma range_le_of_mul_zero {k : ℕ} {A : Mat m n} {B : Mat n k} (h : A * B = 0) :
    ranM B ≤ kerM A := by
  apply range_le_ker_iff.mpr; rw [← mulVecLin_mul, h, mulVecLin_zero]

-- With one solution fixed, the independent Hermitian parameter is supported on ker A:
-- its range lies in ker A and, by self-adjointness, it kills the orthogonal complement.
private lemma free_block (A C : Mat m n) (Y Z : Mat n n) (hy : Y.IsHermitian) (ay : A * Y = C) :
    (Y + Z).IsHermitian ∧ A * (Y + Z) = C ↔ Z.IsHermitian ∧ ranM Z ≤ kerM A := by
  constructor
  · rintro ⟨hs, eq⟩
    have herm := hs.sub hy
    have az : A * Z = 0 := by
      rw [Matrix.mul_add, ay] at eq
      exact add_left_cancel (eq.trans (add_zero C).symm)
    exact ⟨by simpa only [add_sub_cancel_left] using herm, range_le_of_mul_zero az⟩
  · rintro ⟨hz, h⟩
    exact ⟨hy.add hz, by rw [Matrix.mul_add, ay, mul_zero_of_range_le h, add_zero]⟩

private lemma attainment (A C : Mat m n) (Y : Mat n n) (hy : Y.IsHermitian) (ay : A * Y = C) :
    ∃ M N : Mat n n, M.IsHermitian ∧ A * M = C ∧ M.rank + (C * Aᴴ).rank = 2 * C.rank ∧
      N.IsHermitian ∧ A * N = C ∧ N.rank + A.rank = n + C.rank := by
  obtain ⟨T, H, ht, rh, tl, span, ddim⟩ := complements A C
  obtain ⟨Q, rq, kq, qq⟩ := projection_matrix ht
  have cq : C * Q = 0 := mul_zero_of_range_le (rq ▸ tl)
  have qa : Q * Aᴴ = 0 := mul_zero_of_range_le (kq ▸ rh)
  have aq : A * Qᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero]
      using congrArg conjTranspose qa
  let D := 1 - Q
  have dq : D * Q = 0 := by dsimp only [D]; rw [Matrix.sub_mul, Matrix.one_mul, qq, sub_self]
  have qd : Qᴴ * Dᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero] using congrArg conjTranspose dq
  -- In the splitting H ⊕ T, first set the free T-block and both mixed blocks to zero;
  -- then turn on a positive definite form on T. Neither operation changes AY.
  let M := Dᴴ * Y * D
  let N := M + Qᴴ * Q
  have hm : M.IsHermitian := isHermitian_conjTranspose_mul_mul D hy
  have ad : A * Dᴴ = A := by
    dsimp only [D]; rw [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.mul_one, aq,
      sub_zero]
  have cd : C * D = C := by dsimp only [D]; rw [Matrix.mul_sub, Matrix.mul_one, cq, sub_zero]
  have am : A * M = C := by dsimp only [M]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ad, ay, cd]
  have hQ : A * (Qᴴ * Q) = 0 := by rw [← Matrix.mul_assoc, aq, Matrix.zero_mul]
  obtain ⟨hn, an⟩ := (free_block A C M (Qᴴ * Q) hm am).mpr
    ⟨isHermitian_conjTranspose_mul_self _, range_le_of_mul_zero hQ⟩
  change N.IsHermitian at hn; change A * N = C at an
  have mq : M * Q = 0 := by dsimp only [M]; rw [Matrix.mul_assoc, dq, Matrix.mul_zero]
  have qn : Qᴴ * N = Qᴴ * Q := by
    dsimp only [N, M]; rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qd,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← conjTranspose_mul, qq]
  have rM : (M * Aᴴ).rank = C.rank := by rw [← hm.eq, ← conjTranspose_mul, rank_conjTranspose, am]
  have rN : (N * Aᴴ).rank = C.rank := by rw [← hn.eq, ← conjTranspose_mul, rank_conjTranspose, an]
  have htm : T ≤ kerM M := rq ▸ range_le_of_mul_zero mq
  have dis : Disjoint (ranM Aᴴ ⊓ kerM M) T := ht.disjoint.mono_left (inf_le_left.trans rh)
  have dim1 := (ranM Aᴴ ⊓ kerM M).finrank_sup_add_finrank_inf_eq T
  rw [dis.eq_bot, finrank_bot, add_zero] at dim1
  have bound := Submodule.finrank_mono (sup_le (inf_le_right : ranM Aᴴ ⊓ kerM M ≤ kerM M) htm)
  have small := restricted M Aᴴ; have fin := restricted C Aᴴ
  have nm := nullity M; have nc := nullity C
  have lower := (bounds A C M hm am).1
  have minRank : M.rank + (C * Aᴴ).rank = 2 * C.rank := by dsimp only [dim] at *; omega
  -- The Gram identity forces any vector killed by N into H. Since it is also in ker C,
  -- it must belong to the fixed part R = ran A* of the domain.
  have kn : kerM N ≤ kerM Q := by
    intro x hx
    have aux : kerM N ≤ kerM (Qᴴ * N) := by
      dsimp only [kerM]; rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp ..
    have hh : x ∈ kerM (Qᴴ * Q) := qn ▸ aux hx
    simpa only [kerM, ker_mulVecLin_conjTranspose_mul_self] using hh
  have nl : kerM N ≤ kerM C := by
    rw [← an]; dsimp only [kerM]; rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp ..
  have nr : kerM N ≤ ranM Aᴴ := by
    intro x hx; have xl := nl hx; rw [← span] at xl
    obtain ⟨s, hs, t, ht', rfl⟩ := Submodule.mem_sup.mp xl
    have shk := rh hs.1
    have xh : s + t ∈ H := kq ▸ kn hx
    have th : t ∈ H := by simpa using H.sub_mem xh shk
    have tz : t = 0 := Submodule.disjoint_def.mp ht.disjoint t th ht'
    simpa [tz] using hs.1
  have rc := restricted N Aᴴ; rw [inf_eq_right.mpr nr, rN, rank_conjTranspose] at rc
  have nulN := nullity N
  refine ⟨M, N, hm, am, minRank, hn, an, ?_⟩; omega

/-- **The minimum and maximum ranks of a shifted Hermitian solution of a matrix equation.**

Let $A,B$ be complex matrices with $n$ columns. Suppose $AX=B$ has at least one Hermitian
solution, and fix a Hermitian target $P$. Set $C=B-AP$. Among all Hermitian solutions $X$,

$$\min\operatorname{rank}(X-P)=2\operatorname{rank}C-\operatorname{rank}(CA^*),$$

$$\max\operatorname{rank}(X-P)=n+\operatorname{rank}C-\operatorname{rank}A.$$

Both endpoints are attained, possibly by different solutions. No definiteness or full-rank
hypothesis is imposed on the data or the solution.

Source: Y. Tian, *Equalities and inequalities for Hermitian solutions and Hermitian definite
solutions of the two matrix equations $AX=B$ and $AXA^*=B$*, Aequationes Mathematicae 86
(2013), no. 1–2, 107–135, [DOI](https://doi.org/10.1007/s00010-012-0179-1), read in
[arXiv:1301.4238v1](https://arxiv.org/pdf/1301.4238v1#page=7), Theorem 2.1 (2.2)–(2.3),
p. 7, proof p. 8. Tian invokes Lemma 1.10(a), (1.37), p. 4 (Khatri–Mitra [2]), and Lemma
1.13(a), (1.46)–(1.47), p. 5 (Tian [10] and Tian–Liu [21]), as attributed, not read.
The direct congruence construction of the two extremizers is given here. -/
public theorem extremal_ranks (A B : Matrix (Fin m) (Fin n) ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hp : P.IsHermitian) (sol : ∃ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian ∧ A * X = B) :
    let C := B - A * P
    let ranks := {r : ℕ | ∃ X : Matrix (Fin n) (Fin n) ℂ,
      X.IsHermitian ∧ A * X = B ∧ (X - P).rank = r}
    IsLeast ranks (2 * C.rank - (C * Aᴴ).rank) ∧ IsGreatest ranks (n + C.rank - A.rank) := by
  let C := B - A * P
  obtain ⟨X, hx, ax⟩ := sol
  have shift {Z : Mat n n} (hz : A * Z = B) : A * (Z - P) = C := by rw [Matrix.mul_sub, hz]
  obtain ⟨M, N, hm, am, lo, hn, an, hi⟩ := attainment A C (X - P) (hx.sub hp) (shift ax)
  have restore {Z : Mat n n} (az : A * Z = C) : A * (Z + P) = B := by
    rw [Matrix.mul_add, az]; exact sub_add_cancel ..
  refine ⟨⟨⟨M + P, hm.add hp, restore am, ?_⟩, ?_⟩, ⟨⟨N + P, hn.add hp, restore an, ?_⟩, ?_⟩⟩
  · rw [add_sub_cancel_right]; change M.rank = 2 * C.rank - (C * Aᴴ).rank; omega
  · rintro r ⟨Z, hz, az, rfl⟩; have h := (bounds A C (Z - P) (hz.sub hp) (shift az)).1
    change 2 * C.rank - (C * Aᴴ).rank ≤ (Z - P).rank; omega
  · rw [add_sub_cancel_right]; change N.rank = n + C.rank - A.rank; omega
  · rintro r ⟨Z, hz, az, rfl⟩; have h := (bounds A C (Z - P) (hz.sub hp) (shift az)).2
    change (Z - P).rank ≤ n + C.rank - A.rank; omega

end Matrix.HermitianInterpolation
