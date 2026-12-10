/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.QuadraticSignature
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Hessians of strictly Lorentzian polynomials

Following Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Section 2:

* Euler's identity for Hessians, `hessAt_dirDeriv_self`: for a homogeneous polynomial `f` of
  degree `d`, `∑ i, wᵢ H_{∂ᵢ f}(w) = (d - 2) H_f(w)`, and `bform_hessAt_self`:
  `wᵀ H_f(w) w = d (d - 1) f(w)`;
* `strictLorAt_hessAt_of_mem_strict` (Theorem 2.16): the Hessian of a strictly Lorentzian
  polynomial of degree at least two has the Lorentzian signature at every nonzero point with
  nonnegative entries;
* `homDirDeriv_mem_strict`: strictly Lorentzian polynomials are closed under directional
  derivatives in nonzero nonnegative directions;
* `mul_eval_pderiv_pderiv_le_of_mem_strict` (Proposition 2.17) and
  `isRayleigh_of_mem_closure_strict` (Proposition 2.19): limits of strictly Lorentzian
  polynomials of degree `d` are `2 (1 - 1 / d)`-Rayleigh.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

section General

variable {σ : Type*} [Fintype σ]

/-! ### The bilinear form of a matrix -/

theorem bform_comm {A : Matrix σ σ ℝ} (hA : A.IsSymm) (u v : σ → ℝ) :
    bform A u v = bform A v u := by
  rw [bform, bform, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA.eq]

theorem bform_smul (c : ℝ) (A : Matrix σ σ ℝ) (u v : σ → ℝ) :
    bform (c • A) u v = c * bform A u v := by
  simp [bform, smul_mulVec]

theorem bform_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix σ σ ℝ) (u v : σ → ℝ) :
    bform (∑ i ∈ s, A i) u v = ∑ i ∈ s, bform (A i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bform]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [bform, add_mulVec, dotProduct_add]

theorem bform_add_left (A : Matrix σ σ ℝ) (u u' v : σ → ℝ) :
    bform A (u + u') v = bform A u v + bform A u' v := by
  simp [bform, add_dotProduct]

theorem bform_add_right (A : Matrix σ σ ℝ) (u v v' : σ → ℝ) :
    bform A u (v + v') = bform A u v + bform A u v' := by
  simp [bform, mulVec_add, dotProduct_add]

theorem bform_smul_left (A : Matrix σ σ ℝ) (c : ℝ) (u v : σ → ℝ) :
    bform A (c • u) v = c * bform A u v := by
  simp [bform, smul_dotProduct]

theorem bform_smul_right (A : Matrix σ σ ℝ) (c : ℝ) (u v : σ → ℝ) :
    bform A u (c • v) = c * bform A u v := by
  simp [bform, mulVec_smul, dotProduct_smul]

theorem bform_single_single [DecidableEq σ] (A : Matrix σ σ ℝ) (i j : σ) :
    bform A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [bform]

theorem StrictLorAt.smul {A : Matrix σ σ ℝ} {u : σ → ℝ} (h : StrictLorAt A u) {c : ℝ}
    (hc : 0 < c) : StrictLorAt (c • A) u := by
  refine ⟨by rw [bform_smul]; exact mul_pos hc h.1, fun v hv huv => ?_⟩
  rw [bform_smul] at huv ⊢
  exact mul_neg_of_pos_of_neg hc (h.2 v hv ((mul_eq_zero.1 huv).resolve_left hc.ne'))

/-! ### The cone of nonzero vectors with nonnegative entries -/

omit [Fintype σ] in
theorem exists_pos_of_mem_posCone {w : σ → ℝ} (hw : w ∈ posCone) : ∃ k, 0 < w k := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw.2
  exact ⟨k, lt_of_le_of_ne (hw.1 k) (Ne.symm hk)⟩

omit [Fintype σ] in
theorem single_mem_posCone [DecidableEq σ] (k : σ) : (Pi.single k 1 : σ → ℝ) ∈ posCone := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  · simpa using congrFun h k

omit [Fintype σ] in
theorem convex_posCone : Convex ℝ (posCone : Set (σ → ℝ)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), fun h0 => ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simp only [zero_smul, one_smul, zero_add] at h0
    exact hy.2 h0
  · have h1 : a • x ≤ 0 := h0 ▸ le_add_of_nonneg_right (smul_nonneg hb hy.1)
    have h2 : a • x = 0 := le_antisymm h1 (smul_nonneg ha hx.1)
    exact hx.2 ((smul_eq_zero.1 h2).resolve_left ha'.ne')

/-! ### Euler's identity and Hessians -/

omit [Fintype σ] in
theorem hessAt_isSymm (f : MvPolynomial σ ℝ) (w : σ → ℝ) : (hessAt f w).IsSymm :=
  IsSymm.ext fun i j => by simp only [hessAt, of_apply]; rw [pderiv_comm]

theorem eval_dirDeriv (u w : σ → ℝ) (f : MvPolynomial σ ℝ) :
    eval w (dirDeriv u f) = ∑ i, u i * eval w (pderiv i f) := by
  simp [dirDeriv, map_sum, smul_eval]

theorem pderiv_dirDeriv (i : σ) (u : σ → ℝ) (f : MvPolynomial σ ℝ) :
    pderiv i (dirDeriv u f) = dirDeriv u (pderiv i f) := by
  simp only [dirDeriv, map_sum, Derivation.map_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [pderiv_comm]

theorem dirDeriv_zero_left (f : MvPolynomial σ ℝ) : dirDeriv 0 f = 0 := by
  simp [dirDeriv]

theorem dirDeriv_zero_right (u : σ → ℝ) : dirDeriv u (0 : MvPolynomial σ ℝ) = 0 := by
  simp [dirDeriv]

/-- **Euler's identity**, evaluated at a point. -/
theorem eval_dirDeriv_self {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : σ → ℝ) : eval w (dirDeriv w f) = d * eval w f := by
  have h := congrArg (eval w) hf.sum_X_mul_pderiv
  simpa [eval_dirDeriv, map_sum, nsmul_eq_mul] using h

theorem isHomogeneous_dirDeriv {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (u : σ → ℝ) : (dirDeriv u f).IsHomogeneous (d - 1) :=
  (mem_homogeneousSubmodule _ _).1 <| Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ <| (mem_homogeneousSubmodule _ _).2 hf.pderiv

theorem hessAt_dirDeriv (u w : σ → ℝ) (f : MvPolynomial σ ℝ) :
    hessAt (dirDeriv u f) w = ∑ i, u i • hessAt (pderiv i f) w := by
  ext a b
  simp only [hessAt, of_apply, pderiv_dirDeriv, eval_dirDeriv, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [pderiv_comm i a, pderiv_comm i b]

/-- **Euler's identity for Hessians**: for a homogeneous polynomial `f` of degree `d`,
`H_{D_w f}(w) = ∑ i, wᵢ H_{∂ᵢ f}(w) = (d - 2) H_f(w)`. -/
theorem hessAt_dirDeriv_self {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : σ → ℝ) : hessAt (dirDeriv w f) w = ((d - 2 : ℕ) : ℝ) • hessAt f w := by
  ext a b
  have hab : (pderiv a (pderiv b f)).IsHomogeneous (d - 2) := by
    simpa [Nat.sub_sub] using (hf.pderiv (i := b)).pderiv (i := a)
  simp only [hessAt, of_apply, Matrix.smul_apply, smul_eq_mul, pderiv_dirDeriv]
  exact eval_dirDeriv_self hab w

/-- **Euler's identity for Hessians** (Brändén and Huh, proof of Lemma 2.15): for a homogeneous
polynomial `f` of degree `d ≥ 2`, `(d - 2) H_f(w) = ∑ i, wᵢ H_{∂ᵢ f}(w)`. -/
theorem sub_two_smul_hessAt {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (hd : 2 ≤ d) (w : σ → ℝ) :
    ((d : ℝ) - 2) • hessAt f w = ∑ i, w i • hessAt (pderiv i f) w := by
  rw [← hessAt_dirDeriv, hessAt_dirDeriv_self hf, Nat.cast_sub hd, Nat.cast_ofNat]

theorem hessAt_mulVec_self {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : σ → ℝ) : hessAt f w *ᵥ w = ((d - 1 : ℕ) : ℝ) • fun j => eval w (pderiv j f) := by
  ext j
  have h := eval_dirDeriv_self (hf.pderiv (i := j)) w
  rw [eval_dirDeriv] at h
  simp only [mulVec, dotProduct, hessAt, of_apply, Pi.smul_apply, smul_eq_mul, ← h]
  exact Finset.sum_congr rfl fun k _ => by rw [pderiv_comm, mul_comm]

theorem bform_hessAt_self_left {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w v : σ → ℝ) :
    bform (hessAt f w) w v = ((d - 1 : ℕ) : ℝ) * ∑ j, v j * eval w (pderiv j f) := by
  rw [bform_comm (hessAt_isSymm f w), bform, hessAt_mulVec_self hf, dotProduct_smul,
    smul_eq_mul]
  rfl

/-- For a homogeneous polynomial `f` of degree `d`, `wᵀ H_f(w) w = d (d - 1) f(w)`. -/
theorem bform_hessAt_self {f : MvPolynomial σ ℝ} {d : ℕ} (hf : f.IsHomogeneous d)
    (w : σ → ℝ) : bform (hessAt f w) w w = d * (d - 1) * eval w f := by
  have h := eval_dirDeriv_self hf w
  rw [eval_dirDeriv] at h
  rw [bform_hessAt_self_left hf, h]
  cases d with
  | zero => simp
  | succ d => push_cast [Nat.add_sub_cancel]; ring

/-! ### Nonnegative and positive coefficients -/

omit [Fintype σ] in
theorem eval_nonneg_of_coeff_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m)
    {w : σ → ℝ} (hw : 0 ≤ w) : 0 ≤ eval w p := by
  rw [eval_eq]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (hp m) (Finset.prod_nonneg fun i _ => pow_nonneg (hw i) _)

omit [Fintype σ] in
theorem coeff_pderiv_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m) (i : σ)
    (m : σ →₀ ℕ) : 0 ≤ (pderiv i p).coeff m := by
  rw [coeff_pderiv]
  exact mul_nonneg (hp _) (by positivity)

theorem coeff_dirDeriv_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m) {u : σ → ℝ}
    (hu : 0 ≤ u) (m : σ →₀ ℕ) : 0 ≤ (dirDeriv u p).coeff m := by
  simp only [dirDeriv, coeff_sum, coeff_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (coeff_pderiv_nonneg hp i m)

theorem coeff_foldr_dirDeriv_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m)
    {us : List (σ → ℝ)} (hus : ∀ u ∈ us, 0 ≤ u) (m : σ →₀ ℕ) :
    0 ≤ (us.foldr dirDeriv p).coeff m := by
  induction us generalizing m with
  | nil => exact hp m
  | cons u us ih =>
    exact coeff_dirDeriv_nonneg (ih fun u' hu' => hus u' (List.mem_cons_of_mem _ hu'))
      (hus u (by simp)) m

omit [Fintype σ] in
theorem coeff_pderiv_pos {p : MvPolynomial σ ℝ} {d : ℕ}
    (hpd : ∀ m : σ →₀ ℕ, Finsupp.weight 1 m = d + 1 → 0 < p.coeff m) (i : σ) (m : σ →₀ ℕ)
    (hm : Finsupp.weight 1 m = d) : 0 < (pderiv i p).coeff m := by
  rw [coeff_pderiv]
  exact mul_pos (hpd _ (by simp [hm, Finsupp.weight_single])) (by positivity)

theorem coeff_dirDeriv_pos {p : MvPolynomial σ ℝ} {d : ℕ} (hp : ∀ m, 0 ≤ p.coeff m)
    (hpd : ∀ m : σ →₀ ℕ, Finsupp.weight 1 m = d + 1 → 0 < p.coeff m) {u : σ → ℝ}
    (hu : u ∈ posCone) (m : σ →₀ ℕ) (hm : Finsupp.weight 1 m = d) :
    0 < (dirDeriv u p).coeff m := by
  obtain ⟨k, hk⟩ := exists_pos_of_mem_posCone hu
  simp only [dirDeriv, coeff_sum, coeff_smul, smul_eq_mul]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hu.1 i) (coeff_pderiv_nonneg hp i m))
    ⟨k, Finset.mem_univ _, mul_pos hk (coeff_pderiv_pos hpd k m hm)⟩

omit [Fintype σ] in
theorem eval_pos_of_coeff_pos {p : MvPolynomial σ ℝ} {d : ℕ} (hp : ∀ m, 0 ≤ p.coeff m)
    (hpd : ∀ m : σ →₀ ℕ, Finsupp.weight 1 m = d → 0 < p.coeff m) {w : σ → ℝ}
    (hw : w ∈ posCone) : 0 < eval w p := by
  classical
  obtain ⟨k, hk⟩ := exists_pos_of_mem_posCone hw
  have hm : 0 < p.coeff (Finsupp.single k d) := hpd _ (by simp [Finsupp.weight_single])
  rw [eval_eq]
  refine Finset.sum_pos'
    (fun m _ => mul_nonneg (hp m) (Finset.prod_nonneg fun i _ => pow_nonneg (hw.1 i) _))
    ⟨Finsupp.single k d, mem_support_iff.2 hm.ne', mul_pos hm ?_⟩
  refine Finset.prod_pos fun i hi => ?_
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
  exact pow_pos hk _

omit [Fintype σ] in
/-- A polynomial that is homogeneous of degree at most one has vanishing second derivatives. -/
theorem pderiv_pderiv_eq_zero {p : MvPolynomial σ ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (hd : d ≤ 1) (i j : σ) : pderiv i (pderiv j p) = 0 := by
  have h : (pderiv j p).IsHomogeneous 0 := by
    have := hp.pderiv (i := j)
    rwa [show d - 1 = 0 by omega] at this
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

theorem foldr_dirDeriv_eq_zero {p : MvPolynomial σ ℝ} {us : List (σ → ℝ)} (h : 0 ∈ us) :
    us.foldr dirDeriv p = 0 := by
  induction us with
  | nil => simp at h
  | cons u us ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact dirDeriv_zero_left _
    · rw [List.foldr_cons, ih h, dirDeriv_zero_right]

theorem isHomogeneous_foldr_dirDeriv {p : MvPolynomial σ ℝ} {d : ℕ} (hp : p.IsHomogeneous d)
    (us : List (σ → ℝ)) : (us.foldr dirDeriv p).IsHomogeneous (d - us.length) := by
  induction us with
  | nil => simpa using hp
  | cons u us ih =>
    simpa [Nat.sub_sub, Nat.add_comm] using isHomogeneous_dirDeriv ih u

end General

/-! ### Homogeneous polynomials -/

section Homogeneous

variable {n d : ℕ}

theorem isHomogeneous_val (f : H n d) : f.1.IsHomogeneous d := f.2

theorem H_ext {f g : H n d} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The directional derivative of a homogeneous polynomial of degree `d + 1`, as a homogeneous
polynomial of degree `d`. -/
noncomputable def homDirDeriv (u : Fin n → ℝ) (f : H n (d + 1)) : H n d :=
  ⟨dirDeriv u f.1, isHomogeneous_dirDeriv (isHomogeneous_val f) u⟩

theorem homDirDeriv_val (u : Fin n → ℝ) (f : H n (d + 1)) :
    (homDirDeriv u f).1 = dirDeriv u f.1 := rfl

theorem coeff_nonneg_of_mem_P {f : H n d} (hf : f ∈ P n d) (m : Fin n →₀ ℕ) :
    0 ≤ f.1.coeff m := by
  by_cases hm : Finsupp.weight 1 m = d
  · exact (hf m hm).le
  · have : f.1.coeff m = 0 := by
      by_contra h
      exact hm (isHomogeneous_val f h)
    rw [this]

theorem eval_pos_of_mem_P {f : H n d} (hf : f ∈ P n d) {w : Fin n → ℝ} (hw : w ∈ posCone) :
    0 < eval w f.1 :=
  eval_pos_of_coeff_pos (coeff_nonneg_of_mem_P hf) hf hw

/-- Strictly Lorentzian polynomials have positive coefficients. -/
theorem mem_P_of_mem_strict {f : H n d} (hf : f ∈ Ŀ n d) : f ∈ P n d := by
  rcases d with _ | _ | _ | d
  · exact hf
  · exact hf
  · exact hf.1
  · exact hf.1

theorem coeff_nonneg_of_mem_strict {f : H n d} (hf : f ∈ Ŀ n d) (m : Fin n →₀ ℕ) :
    0 ≤ f.1.coeff m :=
  coeff_nonneg_of_mem_P (mem_P_of_mem_strict hf) m

theorem homDirDeriv_mem_P {f : H n (d + 1)} (hf : f ∈ P n (d + 1)) {u : Fin n → ℝ}
    (hu : u ∈ posCone) : homDirDeriv u f ∈ P n d :=
  fun m hm => coeff_dirDeriv_pos (coeff_nonneg_of_mem_P hf) hf hu m hm

/-- Partial derivatives of strictly Lorentzian polynomials of degree at least three are strictly
Lorentzian; this is the definition of `Ŀ`. -/
theorem pderiv_mem_strict {f : H n (d + 3)} (hf : f ∈ Ŀ n (d + 3)) (i : Fin n) :
    (⟨pderiv i f.1, (isHomogeneous_val f).pderiv⟩ : H n (d + 2)) ∈ Ŀ n (d + 2) :=
  hf.2 i

/-- Iterated partial derivatives of a strictly Lorentzian polynomial, down to degree at least
two, are strictly Lorentzian. -/
theorem exists_mem_strict_foldr_pderiv {f : H n d} (hf : f ∈ Ŀ n d) (is : List (Fin n))
    (hlen : is.length + 2 ≤ d) :
    ∃ g : H n (d - is.length), g ∈ Ŀ n (d - is.length) ∧ g.1 = is.foldr (pderiv ·) f.1 := by
  induction is with
  | nil => exact ⟨f, hf, rfl⟩
  | cons i is ih =>
    obtain ⟨g, hg, hgf⟩ := ih (by simp at hlen; omega)
    obtain ⟨e, he⟩ : ∃ e, d - is.length = e + 3 := ⟨d - is.length - 3, by simp at hlen; omega⟩
    have key : ∀ (e : ℕ) (g : H n (e + 3)), g ∈ Ŀ n (e + 3) →
        ∃ g' : H n (e + 2), g' ∈ Ŀ n (e + 2) ∧ g'.1 = pderiv i g.1 :=
      fun e g hg => ⟨_, pderiv_mem_strict hg i, rfl⟩
    rw [List.length_cons, show d - (is.length + 1) = e + 2 by omega, List.foldr_cons, ← hgf]
    revert g
    rw [he]
    intro g hg _
    exact key e g hg

/-- **Unwinding of `Ŀ`**: for a strictly Lorentzian polynomial `f` of degree `d + 2` and indices
`i₁, …, i_d`, the quadratic form `∂_{i₁} ⋯ ∂_{i_d} f` is strictly Lorentzian. -/
theorem exists_mem_strict_two_foldr_pderiv {f : H n d} (hf : f ∈ Ŀ n d) (is : List (Fin n))
    (hlen : is.length + 2 = d) :
    ∃ g : H n 2, g ∈ Ŀ n 2 ∧ g.1 = is.foldr (pderiv ·) f.1 := by
  obtain ⟨g, hg, hgf⟩ := exists_mem_strict_foldr_pderiv hf is hlen.le
  revert g
  rw [show d - is.length = 2 by omega]
  exact fun g hg hgf => ⟨g, hg, hgf⟩

end Homogeneous

/-! ### Theorem 2.16 -/

section HodgeRiemann

variable {n : ℕ}

private theorem strictLorAt_hessAt_aux :
    ∀ (e : ℕ) (f : H n (e + 2)), f ∈ Ŀ n (e + 2) →
      ∀ w ∈ posCone, StrictLorAt (hessAt f.1 w) w
  | 0, f, hf, w, hw => by
    have hP : f ∈ P n 2 := hf.1
    obtain ⟨_, u, hu⟩ := (mem_strict_two_iff f).1 hf
    rw [hessAt_eq_hessian]
    refine hu.of_pos (hessian_isSymm f) ?_
    rw [bform_hessian_self]
    exact mul_pos two_pos (eval_pos_of_mem_P hP hw)
  | e + 1, f, hf, w, hw => by
    classical
    have hfP : f ∈ P n (e + 3) := hf.1
    have hfh : f.1.IsHomogeneous (e + 1 + 2) := isHomogeneous_val f
    have hIH : ∀ i, ∀ v ∈ posCone, StrictLorAt (hessAt (pderiv i f.1) v) v :=
      fun i => strictLorAt_hessAt_aux e ⟨pderiv i f.1, hfh.pderiv⟩ (hf.2 i)
    have hE : ∀ v, ((e + 1 : ℕ) : ℝ) • hessAt f.1 v = ∑ i, v i • hessAt (pderiv i f.1) v := by
      intro v
      rw [← hessAt_dirDeriv, hessAt_dirDeriv_self hfh]
      rfl
    have hrow : ∀ i, ∀ v z : Fin n → ℝ,
        bform (hessAt (pderiv i f.1) v) v z = ((e + 1 : ℕ) : ℝ) * (hessAt f.1 v *ᵥ z) i := by
      intro i v z
      rw [bform_hessAt_self_left (hfh.pderiv (i := i)), show e + 1 + 2 - 1 - 1 = e + 1 by omega]
      congr 1
      simp only [mulVec, dotProduct, hessAt, of_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [pderiv_comm, mul_comm]
    have hunit : ∀ v ∈ posCone, IsUnit (hessAt f.1 v) := by
      intro v hv
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdet
      obtain ⟨z, hz, hFz⟩ := exists_mulVec_eq_zero_iff.2 hdet
      have hneg : ∀ i, bform (hessAt (pderiv i f.1) v) z z < 0 := fun i =>
        (hIH i v hv).2 z hz (by rw [hrow, hFz, Pi.zero_apply, mul_zero])
      have h0 : bform (((e + 1 : ℕ) : ℝ) • hessAt f.1 v) z z = 0 := by
        rw [bform_smul, bform, hFz, dotProduct_zero, mul_zero]
      rw [hE v, bform_sum] at h0
      simp only [bform_smul] at h0
      obtain ⟨k, hk⟩ := exists_pos_of_mem_posCone hv
      have hlt : 0 < ∑ i, v i * -bform (hessAt (pderiv i f.1) v) z z :=
        Finset.sum_pos' (fun i _ => mul_nonneg (hv.1 i) (neg_nonneg.2 (hneg i).le))
          ⟨k, Finset.mem_univ _, mul_pos hk (neg_pos.2 (hneg k))⟩
      simp only [mul_neg, Finset.sum_neg_distrib] at hlt
      linarith
    have hpos : ∀ v ∈ posCone, 0 < bform (hessAt f.1 v) v v := by
      intro v hv
      rw [bform_hessAt_self hfh]
      have h1 : (0 : ℝ) < ((e + 1 + 2 : ℕ) : ℝ) - 1 := by
        push_cast; linarith [e.cast_nonneg (α := ℝ)]
      exact mul_pos (mul_pos (by positivity) h1) (eval_pos_of_mem_P hfP hv)
    have hcont : ContinuousOn (hessAt f.1) posCone :=
      (continuous_matrix fun i j => continuous_eval _).continuousOn
    obtain ⟨k, -⟩ := exists_pos_of_mem_posCone hw
    have hek := single_mem_posCone (σ := Fin n) k
    have hk : hessAt f.1 (Pi.single k 1) =
        ((e + 1 : ℕ) : ℝ)⁻¹ • hessAt (pderiv k f.1) (Pi.single k 1) := by
      rw [eq_inv_smul_iff₀ (by positivity), hE,
        Fintype.sum_eq_single k fun i hi => by simp [hi]]
      simp
    have h₀ : StrictLorAt (hessAt f.1 (Pi.single k 1)) (Pi.single k 1) := by
      rw [hk]
      exact (hIH k _ hek).smul (by positivity)
    exact strictLorAt_of_isPreconnected convex_posCone.isPreconnected hcont
      (fun v _ => hessAt_isSymm _ _) hunit hpos hek h₀ w hw

/-- **Theorem 2.16** of Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
on the cone of nonzero vectors with nonnegative entries: the Hessian of a strictly Lorentzian
polynomial of degree at least two is nonsingular with exactly one positive eigenvalue, witnessed
at every such vector `w`. -/
theorem strictLorAt_hessAt_of_mem_strict {d : ℕ} {f : H n d} (hf : f ∈ Ŀ n d) (hd : 2 ≤ d)
    {w : Fin n → ℝ} (hw : w ∈ posCone) : StrictLorAt (hessAt f.1 w) w := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  exact strictLorAt_hessAt_aux e f hf w hw

/-! ### Directional derivatives -/

/-- Strictly Lorentzian polynomials are closed under directional derivatives in nonzero
directions with nonnegative entries. -/
theorem homDirDeriv_mem_strict {u : Fin n → ℝ} (hu : u ∈ posCone) :
    ∀ {d : ℕ} {f : H n (d + 1)}, f ∈ Ŀ n (d + 1) → homDirDeriv u f ∈ Ŀ n d
  | 0, f, hf => homDirDeriv_mem_P (mem_P_of_mem_strict hf) hu
  | 1, f, hf => homDirDeriv_mem_P (mem_P_of_mem_strict hf) hu
  | 2, f, hf => by
    refine (mem_strict_two_iff _).2 ⟨homDirDeriv_mem_P (mem_P_of_mem_strict hf) hu, u, ?_⟩
    rw [← hessAt_eq_hessian _ u, homDirDeriv_val,
      hessAt_dirDeriv_self (isHomogeneous_val f), show 2 + 1 - 2 = 1 from rfl, Nat.cast_one,
      one_smul]
    exact strictLorAt_hessAt_of_mem_strict hf (by norm_num) hu
  | d + 3, f, hf => by
    refine ⟨homDirDeriv_mem_P (mem_P_of_mem_strict hf) hu, fun i => ?_⟩
    have h := homDirDeriv_mem_strict hu (pderiv_mem_strict hf i)
    have he : (⟨pderiv i (homDirDeriv u f).1, (isHomogeneous_val (homDirDeriv u f)).pderiv⟩ :
        H n (d + 2)) = homDirDeriv u ⟨pderiv i f.1, (isHomogeneous_val f).pderiv⟩ :=
      H_ext (pderiv_dirDeriv i u f.1)
    exact he ▸ h

/-- Iterated directional derivatives of a strictly Lorentzian polynomial in nonzero directions
with nonnegative entries are strictly Lorentzian. -/
theorem exists_mem_strict_foldr_dirDeriv {d : ℕ} {f : H n d} (hf : f ∈ Ŀ n d)
    {us : List (Fin n → ℝ)} (hus : ∀ u ∈ us, u ∈ posCone) (hlen : us.length ≤ d) :
    ∃ g : H n (d - us.length), g ∈ Ŀ n (d - us.length) ∧ g.1 = us.foldr dirDeriv f.1 := by
  induction us with
  | nil => exact ⟨f, hf, rfl⟩
  | cons u us ih =>
    obtain ⟨g, hg, hgf⟩ := ih (fun u' hu' => hus u' (List.mem_cons_of_mem _ hu'))
      (by simp at hlen; omega)
    obtain ⟨e, he⟩ : ∃ e, d - us.length = e + 1 := ⟨d - us.length - 1, by simp at hlen; omega⟩
    have hu : u ∈ posCone := hus u (by simp)
    rw [List.length_cons, show d - (us.length + 1) = e by omega, List.foldr_cons, ← hgf]
    revert g
    rw [he]
    intro g hg _
    exact ⟨_, homDirDeriv_mem_strict hu hg, rfl⟩

/-! ### Propositions 2.17 and 2.19 -/

/-- **Proposition 2.17** of Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
on the cone of nonzero vectors with nonnegative entries: a strictly Lorentzian polynomial `f`
of degree `d ≥ 2` satisfies `f ∂ᵢ ∂ⱼ f ≤ 2 (1 - 1 / d) ∂ᵢ f ∂ⱼ f` at every such vector. -/
theorem mul_eval_pderiv_pderiv_le_of_mem_strict {d : ℕ} {f : H n d} (hf : f ∈ Ŀ n d)
    (hd : 2 ≤ d) {w : Fin n → ℝ} (hw : w ∈ posCone) (i j : Fin n) :
    eval w f.1 * eval w (pderiv i (pderiv j f.1)) ≤
      2 * (1 - 1 / (d : ℝ)) * (eval w (pderiv i f.1) * eval w (pderiv j f.1)) := by
  classical
  have hfh := isHomogeneous_val f
  have hP := mem_P_of_mem_strict hf
  have hf0 := coeff_nonneg_of_mem_P hP
  set A := hessAt f.1 w with hA
  have hsymm : A.IsSymm := hessAt_isSymm _ _
  have hS : StrictLorAt A w := strictLorAt_hessAt_of_mem_strict hf hd hw
  have hAM := hS.atMostOnePos hsymm
  set a := eval w f.1
  set g : Fin n → ℝ := fun k => eval w (pderiv k f.1) with hg
  have ha : 0 < a := eval_pos_of_mem_P hP hw
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hgpos : ∀ k, 0 < g k := fun k =>
    eval_pos_of_coeff_pos (coeff_pderiv_nonneg hf0 k) (coeff_pderiv_pos hP k) hw
  have hAnn : ∀ k l, 0 ≤ A k l := fun k l =>
    eval_nonneg_of_coeff_nonneg (coeff_pderiv_nonneg (coeff_pderiv_nonneg hf0 _) _) hw.1
  set D : ℝ := ((d' + 1 : ℕ) : ℝ) with hD
  have hD1 : 0 < D - 1 := by
    rw [hD]; push_cast; have : (1 : ℝ) ≤ d' := by exact_mod_cast (by omega : 1 ≤ d')
    linarith
  have hww : bform A w w = D * (D - 1) * a := bform_hessAt_self hfh w
  have hwv : ∀ v, bform A w v = (D - 1) * ∑ k, v k * g k := by
    intro v
    rw [hA, bform_hessAt_self_left hfh, hD, Nat.add_sub_cancel]
    push_cast
    ring
  set v : Fin n → ℝ := g j • Pi.single i 1 + g i • Pi.single j 1 with hv
  have hvv : bform A v v =
      g j ^ 2 * A i i + g j * g i * A i j + g i * g j * A j i + g i ^ 2 * A j j := by
    simp only [hv, bform_add_left, bform_add_right, bform_smul_left, bform_smul_right,
      bform_single_single]
    ring
  have hgv : ∑ k, v k * g k = 2 * (g i * g j) := by
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply]
    ring
  have hAji : A j i = A i j := hsymm.apply i j
  have key := hAM w v (by rw [hww]; positivity)
  rw [hww, hwv, hgv, hvv, hAji] at key
  have hgij : 0 < g i * g j := mul_pos (hgpos i) (hgpos j)
  have hlow : 2 * (g i * g j) * A i j ≤
      g j ^ 2 * A i i + g j * g i * A i j + g i * g j * A i j + g i ^ 2 * A j j := by
    nlinarith [hAnn i i, hAnn j j, sq_nonneg (g i), sq_nonneg (g j)]
  have hDa : 0 < D * (D - 1) * a := by positivity
  have h1 : D * (D - 1) * a * (2 * (g i * g j) * A i j) ≤
      ((D - 1) * (2 * (g i * g j))) ^ 2 :=
    (mul_le_mul_of_nonneg_left hlow hDa.le).trans key
  have h2 : D * a * A i j ≤ 2 * (D - 1) * (g i * g j) := by
    have hc : 0 < 2 * (D - 1) * (g i * g j) := by positivity
    refine le_of_mul_le_mul_right ?_ hc
    nlinarith
  have hDpos : 0 < D := by linarith
  change a * A i j ≤ 2 * (1 - 1 / D) * (g i * g j)
  rw [show 2 * (1 - 1 / D) * (g i * g j) = 2 * (D - 1) * (g i * g j) / D by
    field_simp, le_div_iff₀ hDpos]
  linarith

/-- Strictly Lorentzian polynomials of degree `d` are `2 (1 - 1 / d)`-Rayleigh. -/
theorem isRayleigh_of_mem_strict {d : ℕ} {f : H n d} (hf : f ∈ Ŀ n d) :
    IsRayleigh (2 * (1 - 1 / (d : ℝ))) f.1 := by
  have hf0 := coeff_nonneg_of_mem_strict hf
  refine ⟨hf0, fun us hus i j w hw => ?_⟩
  have hc : 0 ≤ 2 * (1 - 1 / (d : ℝ)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num
    · have : 1 / (d : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd
      linarith
  have hg0 := coeff_foldr_dirDeriv_nonneg hf0 hus
  have hR : 0 ≤ 2 * (1 - 1 / (d : ℝ)) * (eval w (pderiv i (us.foldr dirDeriv f.1)) *
      eval w (pderiv j (us.foldr dirDeriv f.1))) :=
    mul_nonneg hc (mul_nonneg (eval_nonneg_of_coeff_nonneg (coeff_pderiv_nonneg hg0 i) hw)
      (eval_nonneg_of_coeff_nonneg (coeff_pderiv_nonneg hg0 j) hw))
  have hgh := isHomogeneous_foldr_dirDeriv (isHomogeneous_val f) us
  by_cases hdeg : d - us.length ≤ 1
  · rw [pderiv_pderiv_eq_zero hgh hdeg, map_zero, mul_zero]
    exact hR
  by_cases hzero : (0 : Fin n → ℝ) ∈ us
  · rw [foldr_dirDeriv_eq_zero hzero]
    simp
  have hus' : ∀ u ∈ us, u ∈ posCone := fun u hu => ⟨hus u hu, fun h => hzero (h ▸ hu)⟩
  obtain ⟨g, hg, hgf⟩ := exists_mem_strict_foldr_dirDeriv hf hus' (by omega)
  by_cases hw0 : w = 0
  · subst hw0
    have : eval 0 (us.foldr dirDeriv f.1) = 0 := by
      rw [eval_zero, constantCoeff_eq]
      by_contra h
      have := hgh h
      simp at this
      omega
    rw [this, zero_mul]
    exact hR
  have h := mul_eval_pderiv_pderiv_le_of_mem_strict hg (by omega) ⟨hw, hw0⟩ i j
  rw [hgf] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have hpos : (0 : ℝ) < ((d - us.length : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hle : ((d - us.length : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le _ _
    have := one_div_le_one_div_of_le hpos hle
    linarith
  · exact mul_nonneg (eval_nonneg_of_coeff_nonneg (coeff_pderiv_nonneg hg0 i) hw)
      (eval_nonneg_of_coeff_nonneg (coeff_pderiv_nonneg hg0 j) hw)

/-- The linear map `p ↦ ∑ i, uᵢ ∂ᵢ p`. -/
private noncomputable def dirDerivLin (u : Fin n → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i, u i • (pderiv i).toLinearMap

private noncomputable def foldrLin (us : List (Fin n → ℝ)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  us.foldr (fun u L => dirDerivLin u ∘ₗ L) LinearMap.id

private theorem foldrLin_apply (us : List (Fin n → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    foldrLin us p = us.foldr dirDeriv p := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change dirDerivLin u (foldrLin us p) = dirDeriv u (us.foldr dirDeriv p)
    rw [← ih]
    simp [dirDerivLin, dirDeriv]

/-- Linear functionals of the coefficients are continuous on `H n d`. -/
theorem continuous_linearMap_val {d : ℕ} (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    Continuous fun f : H n d => φ f.1 := by
  let _ : TopologicalSpace (homogeneousSubmodule (Fin n) ℝ d) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (homogeneousSubmodule (Fin n) ℝ d) := ⟨rfl⟩
  exact IsModuleTopology.continuous_of_linearMap (φ ∘ₗ (homogeneousSubmodule (Fin n) ℝ d).subtype)

private theorem continuous_eval_foldr {d : ℕ} (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ]
    MvPolynomial (Fin n) ℝ) (us : List (Fin n → ℝ)) (w : Fin n → ℝ) :
    Continuous fun f : H n d => eval w (L (us.foldr dirDeriv f.1)) := by
  have h := continuous_linearMap_val (d := d) ((aeval w).toLinearMap ∘ₗ L ∘ₗ foldrLin us)
  simpa [foldrLin_apply, coe_aeval_eq_eval] using h

theorem isClosed_setOf_isRayleigh {d : ℕ} (c : ℝ) :
    IsClosed {f : H n d | IsRayleigh c f.1} := by
  simp only [IsRayleigh, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun m =>
    isClosed_le continuous_const (continuous_linearMap_val (lcoeff ℝ m))) ?_
  refine isClosed_iInter fun us => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun j => isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  refine isClosed_le ?_ ?_
  · exact (continuous_eval_foldr LinearMap.id us w).mul
      (continuous_eval_foldr ((pderiv i).toLinearMap ∘ₗ (pderiv j).toLinearMap) us w)
  · exact continuous_const.mul ((continuous_eval_foldr (pderiv i).toLinearMap us w).mul
      (continuous_eval_foldr (pderiv j).toLinearMap us w))

/-- **Proposition 2.19** of Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020),
for limits of strictly Lorentzian polynomials: every polynomial in the closure of the strictly
Lorentzian polynomials of degree `d` is `2 (1 - 1 / d)`-Rayleigh. -/
theorem isRayleigh_of_mem_closure_strict {d : ℕ} {f : H n d} (hf : f ∈ closure (Ŀ n d)) :
    IsRayleigh (2 * (1 - 1 / (d : ℝ))) f.1 :=
  closure_minimal (fun _ hg => isRayleigh_of_mem_strict hg) (isClosed_setOf_isRayleigh _) hf

end HodgeRiemann

end MathlibExt.Combinatorics.Lorentzian
