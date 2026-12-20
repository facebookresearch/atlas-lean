/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Possible ranks of finite extreme real correlation matrices

The independent entries of a real symmetric matrix are indexed by unordered pairs with
repetition. Testing its quadratic form on an axis for each diagonal pair and on the normalized
sum of two axes for each distinct pair determines all of those entries.
-/

open Set Finset Module

namespace Matrix.RealElliptope

/-- **The unit vector attached to an unordered pair of coordinate axes.**

A repeated pair $(i,i)$ gives $e_i$; a distinct pair $(i,j)$ gives $(e_i+e_j)/\sqrt 2$.

Source: J. Kiukas and J.-P. Pellonpää, *A note on infinite extreme correlation matrices*,
Linear Algebra and its Applications 428 (2008), nos. 11–12, 2501–2508,
[DOI](https://doi.org/10.1016/j.laa.2007.12.001), read in
[arXiv:math/0612537v1](https://arxiv.org/pdf/math/0612537v1#page=6), Remark 2, pp. 6–7.
The remark attributes the finite construction to C.-K. Li and B.-S. Tam, *A note on extreme
correlation matrices*, SIAM Journal on Matrix Analysis and Applications 15 (1994), 903–908,
§2.1 (not read; unverified). -/
@[expose] public noncomputable def pairVector {ι : Type*} [DecidableEq ι] : Sym2 ι → ι → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then Pi.single i 1 else
    (Real.sqrt 2)⁻¹ • (Pi.single i 1 + Pi.single j 1), by
      intro i j; by_cases e : i = j
      · subst j; rfl
      · simp [e, Ne.symm e, add_comm]⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private abbrev M (ι : Type*) := Matrix ι ι ℝ

private abbrev corr (ι : Type*) := {X : M ι | X.PosSemidef ∧ ∀ i, X i i = 1}

private abbrev sand (V : Matrix ι κ ℝ) (S : M ι) := Vᵀ * S * V

private abbrev gram (V : Matrix ι κ ℝ) := Vᵀ * V

private abbrev detects (V : Matrix ι κ ℝ) := ∀ S : M ι, S.IsSymm → (∀ j, sand V S j j = 0) → S = 0

omit [Fintype ι] in
private lemma positive_shift [Finite ι] (S : M ι) (hs : S.IsSymm) :
    ∃ e : ℝ, 0 < e ∧ (1 + e • S).PosSemidef ∧ (1 - e • S).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  have h := isHermitian_iff_isSymm.mpr hs
  let d := h.eigenvalues; let U := Unitary.conjStarAlgAut ℝ (M ι) h.eigenvectorUnitary
  have spec : S = U (diagonal d) := h.spectral_theorem
  let L := 1 + ∑ j, |d j|
  have large (i) : |d i| ≤ L := by
    dsimp [L]
    linarith [single_le_sum (f := fun j ↦ |d j|) (fun j _ ↦ abs_nonneg (d j)) (mem_univ i)]
  have pos : 0 < L := by dsimp [L]; positivity
  have bound (i) : |L⁻¹ * d i| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos pos, inv_mul_le_iff₀ pos, mul_one]; exact large i
  have pd (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : (U (diagonal f)).PosSemidef :=
    (PosSemidef.diagonal hf).mul_mul_conjTranspose_same _
  refine ⟨L⁻¹, inv_pos.mpr pos, ?_, ?_⟩
  · have z := pd (fun i ↦ 1 + L⁻¹ * d i) (fun i ↦ by have := (abs_le.mp (bound i)).1; linarith)
    rw [spec]; convert z using 1
    rw [← map_smul, ← map_one U, ← map_add, ← diagonal_smul, ← diagonal_one, diagonal_add]; rfl
  · have z := pd (fun i ↦ 1 - L⁻¹ * d i) (fun i ↦ sub_nonneg.mpr (abs_le.mp (bound i)).2)
    rw [spec]; convert z using 1
    rw [← map_smul, ← map_one U, ← map_sub, ← diagonal_smul, ← diagonal_one, diagonal_sub]; rfl

omit [DecidableEq κ] in
private lemma test_of_extreme (V : Matrix ι κ ℝ) (R : Matrix κ ι ℝ) (vr : V * R = 1)
    (he : gram V ∈ (corr κ).extremePoints ℝ) : detects V := by
  intro S hs invisible
  obtain ⟨t, ht, plus, minus⟩ := positive_shift S hs
  let G := gram V; let D := sand V S
  -- Perturb within the support so that both endpoints retain the unit diagonal.
  have ps : (G + t • D).PosSemidef := by
    have h := plus.conjTranspose_mul_mul_same V
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] using h
  have ms : (G - t • D).PosSemidef := by
    have h := minus.conjTranspose_mul_mul_same V
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] using h
  have d0 (j) : D j j = 0 := invisible j
  have x : G + t • D ∈ corr κ :=
    ⟨ps, fun j ↦ by
      simp [Matrix.add_apply, Matrix.smul_apply, d0, show G j j = 1 from he.1.2 j]⟩
  have y : G - t • D ∈ corr κ :=
    ⟨ms, fun j ↦ by
      simp [Matrix.sub_apply, Matrix.smul_apply, d0, show G j j = 1 from he.1.2 j]⟩
  have mid : G ∈ openSegment ℝ (G + t • D) (G - t • D) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩; module
  have g := he.2 x y mid
  change G + t • D = G at g
  have dz : D = 0 :=
    (smul_eq_zero.mp (add_left_cancel (g.trans (add_zero G).symm))).resolve_left ht.ne'
  calc S = Rᵀ * D * R := by
         dsimp only [D, sand]
         rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, vr,
           transpose_one, Matrix.one_mul, Matrix.mul_assoc, vr, Matrix.mul_one]
       _ = 0 := by rw [dz, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq κ] in
private lemma extreme_of_test (V : Matrix ι κ ℝ) (R : Matrix κ ι ℝ) (vr : V * R = 1)
    (unit : ∀ i, gram V i i = 1) (hd : detects V) : gram V ∈ (corr κ).extremePoints ℝ := by
  classical
  have ps : (gram V).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  refine ⟨⟨ps, unit⟩, ?_⟩
  intro X hx Y hy seg
  obtain ⟨a, b, ha, hb, _, eq⟩ := seg
  -- Positivity forces each endpoint to vanish on the kernel of the Gram factor.
  have kill (u : κ → ℝ) (vu : V *ᵥ u = 0) : X *ᵥ u = 0 := by
    have e := congrArg (fun T : M κ ↦ u ⬝ᵥ (T *ᵥ u)) eq
    change _ = u ⬝ᵥ ((Vᵀ * V) *ᵥ u) at e
    simp only [← mulVec_mulVec, vu, mulVec_zero, dotProduct_zero, add_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at e
    have p := hx.1.dotProduct_mulVec_nonneg u; have q := hy.1.dotProduct_mulVec_nonneg u
    rw [← hx.1.dotProduct_mulVec_zero_iff]; simp only [star_trivial] at *
    nlinarith [mul_nonneg hb.le q]
  have xr : X * (R * V) = X := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro u
    have v : V *ᵥ (u - (R * V) *ᵥ u) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, vr, Matrix.one_mul, sub_self]
    have z := kill _ v; rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at z; exact z.symm
  have xl : (R * V)ᵀ * X = X := by
    simpa only [transpose_mul, hx.1.isHermitian.isSymm.eq] using congrArg transpose xr
  let K := Rᵀ * X * R
  have back : Vᵀ * K * V = X := by
    dsimp only [K]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, xl, Matrix.mul_assoc, xr]
  have kh : K.IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial]
      using isHermitian_conjTranspose_mul_mul R hx.1.isHermitian
  have z : K - 1 = 0 := hd _ ((kh.sub isHermitian_one).isSymm) (fun i ↦ by
    dsimp only [sand]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, back, Matrix.sub_apply, hx.2,
      show (Vᵀ * V) i i = 1 from unit i, sub_self])
  rw [sub_eq_zero.mp z, Matrix.mul_one] at back; exact back.symm

omit [DecidableEq ι] [DecidableEq κ] in
private lemma size_of_detects (V : Matrix ι κ ℝ) (h : detects V) :
    Fintype.card (Sym2 ι) ≤ Fintype.card κ := by
  let S := fun z : Sym2 ι → ℝ ↦ Matrix.of (fun i j ↦ z s(i, j))
  let L : (Sym2 ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun z j ↦ sand V (S z) j j
      map_add' := by
        intro f g; have e : S (f + g) = S f + S g := rfl
        dsimp only [sand]; rw [e, Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := by
        intro c f; have e : S (c • f) = c • S f := rfl
        dsimp only [sand]; rw [e, Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp; rw [Submodule.eq_bot_iff]; intro f hf
    have zz : S f = 0 := h _ (by ext i j; exact congrArg f Sym2.eq_swap)
      (fun j ↦ congrFun (LinearMap.mem_ker.mp hf) j)
    funext x; induction x using Sym2.ind with | _ i j => exact congrArg (fun T : M ι ↦ T i j) zz
  simpa using LinearMap.finrank_le_finrank_of_injective inj

omit [DecidableEq κ] in
private lemma gram_rank (V : Matrix ι κ ℝ) (R : Matrix κ ι ℝ) (vr : V * R = 1) :
    (gram V).rank = Fintype.card ι := by
  rw [gram, ← conjTranspose_eq_transpose_of_trivial, rank_conjTranspose_mul_self]
  have h := rank_mul_le_left V R; rw [vr, rank_one] at h; exact le_antisymm V.rank_le_card_height h

omit [DecidableEq κ] in
private lemma necessity (C : M κ) (h : C ∈ (corr κ).extremePoints ℝ) :
    C.rank * (C.rank + 1) / 2 ≤ Fintype.card κ := by
  classical
  let d := h.1.1.1.eigenvalues
  let U := h.1.1.1.eigenvectorUnitary
  have spec : C = U.val * diagonal d * U.valᵀ := h.1.1.1.spectral_theorem
  -- Drop precisely the zero spectral coordinates to obtain a right-invertible Gram factor.
  let I := {i // d i ≠ 0}
  let E : Matrix I κ ℝ := of fun i j ↦ if i.val = j then √(d j) else 0
  let P : Matrix κ I ℝ := of fun i j ↦ if j.val = i then (√(d i))⁻¹ else 0
  have nonneg (j) : 0 ≤ d j := h.1.1.eigenvalues_nonneg j
  have ep : E * P = 1 := by
    ext i j; rw [Matrix.mul_apply, sum_eq_single i.val]
    · by_cases eq : i = j
      · subst j
        have p : 0 < √(d i.val) := Real.sqrt_pos.mpr (lt_of_le_of_ne (nonneg _) i.2.symm)
        simp [E, P, p.ne']
      · have hn : j.val ≠ i.val := fun e ↦ eq (Subtype.ext e.symm); simp [E, P, hn, eq]
    · intro k _ ne; simp [E, ne.symm]
    · simp
  have ee : Eᵀ * E = diagonal d := by
    ext i j; rw [Matrix.mul_apply]; by_cases hi : d i = 0
    · have z : ∀ k : I, k.val ≠ i := fun k e ↦ k.2 (e ▸ hi)
      simp [E, transpose_apply, z, diagonal_apply, hi]
    · rw [sum_eq_single (⟨i, hi⟩ : I)]
      · by_cases eq : i = j
        · subst j; simp [E, transpose_apply, ← sq, Real.sq_sqrt (nonneg _)]
        · simp [E, eq, transpose_apply]
      · intro k _ ne; have hki : k.val ≠ i := fun e ↦ ne (Subtype.ext e)
        simp [E, transpose_apply, hki]
      · simp
  let V := E * U.valᵀ; let R := U.val * P
  have vr : V * R = 1 := by
    dsimp only [V, R]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᵀ U.val,
      show U.valᵀ * U.val = 1 from U.property.1, Matrix.one_mul, ep]
  have eq : gram V = C := by
    dsimp only [gram, V]
    rw [transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc U.val Eᵀ E, ee, ← spec]
  have card := size_of_detects V (test_of_extreme V R vr (by rwa [eq]))
  rw [Sym2.card, Nat.choose_two_right, Nat.add_sub_cancel] at card
  rw [← eq, gram_rank V R vr, Nat.mul_comm]; exact card

private abbrev axis (i : ι) : ι → ℝ := Pi.single i 1

private noncomputable abbrev c : ℝ := (√2)⁻¹

private noncomputable def pairFrame (L : κ → Sym2 ι) : Matrix ι κ ℝ :=
  of fun i j ↦ pairVector (L j) i

omit [Fintype ι] in
private lemma col_eq (i j : ι) :
    pairVector s(i, j) = if i = j then axis i else c • (axis i + axis j) := rfl

private lemma sqc : c * c = 1 / 2 := by
  dsimp only [c]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma vunit (p : Sym2 ι) : pairVector p ⬝ᵥ pairVector p = 1 := by
  induction p using Sym2.ind with | _ i j =>
    rw [col_eq]; split_ifs with e
    · simp [axis]
    · simp [dotProduct_smul, dotProduct_add, axis, e, Ne.symm e, smul_eq_mul]; nlinarith [sqc]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma at_col (V : Matrix ι κ ℝ) (S : M ι) (j) :
    sand V S j j = V.col j ⬝ᵥ (S *ᵥ V.col j) := by
  dsimp only [sand]; rw [Matrix.mul_assoc]; rfl

omit [DecidableEq κ] in
private lemma frame_extreme (L : κ → Sym2 ι) (hl : Function.Surjective L) :
    gram (pairFrame L) ∈ (corr κ).extremePoints ℝ ∧ (gram (pairFrame L)).rank = Fintype.card ι := by
  classical
  let V := pairFrame L
  let g := fun i ↦ (hl s(i, i)).choose
  have eg i : L (g i) = s(i, i) := (hl _).choose_spec
  let R : Matrix κ ι ℝ := of fun j i ↦ if j = g i then 1 else 0
  have vr : V * R = 1 := by
    ext i k; rw [Matrix.mul_apply, sum_eq_single (g k)]
    · simp [R, V, pairFrame, eg, col_eq, axis, Matrix.one_apply, Pi.single_apply]
    · intro j _ ne; simp [R, ne]
    · simp
  refine ⟨extreme_of_test V R vr ?_ ?_, gram_rank V R vr⟩
  · intro j; exact vunit (L j)
  · intro S hs h; have eval (i j) : pairVector s(i, j) ⬝ᵥ (S *ᵥ pairVector s(i, j)) = 0 := by
      obtain ⟨k, hk⟩ := hl s(i, j); have z := h k; rw [at_col] at z
      change pairVector (L k) ⬝ᵥ (S *ᵥ pairVector (L k)) = 0 at z; rwa [hk] at z
    -- Diagonal labels recover the diagonal; the mixed labels recover one off-diagonal entry.
    have diag (i) : S i i = 0 := by simpa [col_eq, axis] using eval i i
    ext i j; by_cases e : i = j
    · subst j; exact diag i
    · have v := eval i j
      simp [col_eq, e, smul_dotProduct, dotProduct_smul, mulVec_smul, mulVec_add,
        add_dotProduct, dotProduct_add, axis, diag, hs.apply i j] at v
      have hn : c ≠ 0 := by dsimp [c]; positivity
      simp_all

private lemma rank_iff {n r : ℕ} (hr : 0 < r) :
    (∃ C : M (Fin n), C ∈ (corr (Fin n)).extremePoints ℝ ∧ C.rank = r) ↔ r * (r + 1) / 2 ≤ n := by
  constructor
  · rintro ⟨C, h, rfl⟩; simpa using necessity C h
  · intro h
    let I := Sym2 (Fin r); let e := Fintype.equivFin I
    have sz : Fintype.card I ≤ n := by
      simpa only [I, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
        Nat.add_sub_cancel, Nat.mul_comm (r + 1) r] using h
    let a : Fin r := ⟨0, hr⟩
    let L : Fin n → I := fun j ↦ if hj : j.val < Fintype.card I then e.symm ⟨j.val, hj⟩ else s(a, a)
    have onto : Function.Surjective L := by
      intro p; refine ⟨⟨(e p).val, lt_of_lt_of_le (e p).isLt sz⟩, ?_⟩; simp [L, (e p).isLt]
    obtain ⟨good, rank⟩ := frame_extreme L onto; exact ⟨_, good, rank.trans (Fintype.card_fin _)⟩

/-- **An extreme real correlation matrix of positive rank $r$ exists exactly when $r(r+1)/2\le n$.**

In the convex set of real positive semidefinite $n$-by-$n$ matrices with diagonal one,
a positive rank $r$ occurs at an extreme point exactly at or above this threshold.
An explicit witness is the Gram matrix of the $r$ axes $e_i$ and the $r(r-1)/2$ vectors
$(e_i+e_j)/\sqrt 2$ for $i<j$. The vectors may be listed in any order, and any of them may
be repeated as long as every unordered pair (including the diagonal pairs) is represented.

Source: J. Kiukas and J.-P. Pellonpää, *A note on infinite extreme correlation matrices*,
Linear Algebra and its Applications 428 (2008), nos. 11–12, 2501–2508,
[DOI](https://doi.org/10.1016/j.laa.2007.12.001), read in
[arXiv:math/0612537v1](https://arxiv.org/pdf/math/0612537v1#page=1). On p. 1 the authors
report the finite real rank threshold $r^2+r\le 2n$ and credit it to R. Grone, S. Pierce and
W. Watkins, *Extremal correlation matrices*, Linear Algebra and its Applications 134 (1990),
63–70 (not read; unverified). Remark 2, pp. 6–7, credits the finite construction to C.-K. Li
and B.-S. Tam, *A note on extreme correlation matrices*, SIAM Journal on Matrix Analysis and
Applications 15 (1994), 903–908, §2.1 (not read; unverified). The arbitrary covering-list
formulation is proved here. -/
public theorem extreme_rank_iff_and_pair_gram {n r : ℕ} (hr : 0 < r) :
    let elliptope := {C : Matrix (Fin n) (Fin n) ℝ | C.PosSemidef ∧ ∀ i, C i i = 1}
    ((∃ C ∈ elliptope.extremePoints ℝ, C.rank = r) ↔ r * (r + 1) / 2 ≤ n) ∧
      ∀ L : Fin n → Sym2 (Fin r), Function.Surjective L →
        let V : Matrix (Fin r) (Fin n) ℝ := of fun i j ↦ pairVector (L j) i
        Vᵀ * V ∈ elliptope.extremePoints ℝ ∧ (Vᵀ * V).rank = r := by
  refine ⟨rank_iff hr, ?_⟩
  intro L h; obtain ⟨he, hk⟩ := frame_extreme L h
  exact ⟨he, hk.trans (Fintype.card_fin _)⟩

end Matrix.RealElliptope
