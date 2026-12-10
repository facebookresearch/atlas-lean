/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Lorentzian.MConvexShift
public import MathlibExt.Combinatorics.Lorentzian.QuadraticSignature
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The operators `1 + θ wᵢ ∂ⱼ` preserve Lorentzian polynomials

Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), Proposition 2.7: if
`f ∈ L n d` and `θ ≥ 0`, then `(1 + θ wᵢ ∂ⱼ) f ∈ L n d`.

* `iterPderiv α`: the iterated partial derivative `∂^α`, a linear endomorphism of the polynomial
  ring, and `iterPderivH α hα f ∈ H n m` for `f ∈ H n (d + m)` and `|α| = d`;
* `mem_L_add_two_iff`: the unwound definition of `L` (Definition 2.6), `f ∈ L n (d + 2)` if and
  only if `f` has nonnegative coefficients, lies in `M n (d + 2)` when `d ≥ 1`, and all `∂^α f`
  with `|α| = d` lie in `L n 2`; `isClosed_setOf_iterPderivH_mem_L_two`: the last condition is
  closed;
* `IsLorQuad`: a polynomial that is a quadratic form in `L n 2`. Through `mem_L_two_iff`, the
  interlacing statements of the paper become linear algebra: a Lorentzian quadratic form `q` is
  nonpositive on the kernel of `∂ⱼ q` (`IsLorQuad.eval_nonpos`, `hessian_nonpos_on_ker`), hence
  `q + θ wᵢ ∂ⱼ q` is Lorentzian (`IsLorQuad.shiftOp`), and so is `∂ᵢ C + φ ∂ⱼ C + θ wᵢ ∂ᵢ ∂ⱼ C`
  for a cubic `C` with `∂ᵢ ∂ⱼ C ≠ 0` (`isLorQuad_pderiv_add`);
* `isLorQuad_pderiv_add_of_eq_zero`: the degenerate case `∂ᵢ ∂ⱼ C = 0`, by the paper's limit
  argument, using the symmetric exchange property of the support of `C`;
* `quadDeriv_shift`, `mem_L_of_shift` and `shiftOpH_mem_L` (Proposition 2.7).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Finsupp Filter Topology
open scoped Matrix
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

/-! ### Iterated partial derivatives -/

section IterPderiv

variable {σ : Type*}

/-- Post-composition with the partial derivative `∂ᵢ`, the step of `iterPderiv`. -/
noncomputable def pderivComp (i : σ) (L : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  (pderiv i).toLinearMap ∘ₗ L

instance : LeftCommutative (pderivComp (σ := σ)) :=
  ⟨fun i k L => LinearMap.ext fun p =>
    show pderiv i (pderiv k (L p)) = pderiv k (pderiv i (L p)) from pderiv_comm i k (L p)⟩

/-- The iterated partial derivative `∂^α = ∏ᵢ ∂ᵢ ^ αᵢ`. -/
noncomputable def iterPderiv (α : σ →₀ ℕ) : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  Multiset.foldr pderivComp LinearMap.id (toMultiset α)

@[simp]
theorem iterPderiv_zero (p : MvPolynomial σ ℝ) : iterPderiv (0 : σ →₀ ℕ) p = p := by
  simp [iterPderiv]

theorem iterPderiv_add_single (α : σ →₀ ℕ) (i : σ) (p : MvPolynomial σ ℝ) :
    iterPderiv (α + single i 1) p = pderiv i (iterPderiv α p) := by
  rw [iterPderiv, toMultiset_add, toMultiset_single, one_nsmul, add_comm, Multiset.singleton_add,
    Multiset.foldr_cons]
  rfl

theorem iterPderiv_single (i : σ) (p : MvPolynomial σ ℝ) :
    iterPderiv (single i 1) p = pderiv i p := by
  simpa using iterPderiv_add_single 0 i p

/-- Induction on exponent vectors, adding one unit vector at a time. -/
theorem induction_add_single {P : (σ →₀ ℕ) → Prop} (h0 : P 0)
    (hs : ∀ α i, P α → P (α + single i 1)) (α : σ →₀ ℕ) : P α := by
  refine Finsupp.induction α h0 fun a b f _ _ hf => ?_
  have key : ∀ k : ℕ, P (f + single a k) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ihk => rw [Finsupp.single_add, ← add_assoc]; exact hs _ _ ihk
  rw [add_comm]
  exact key b

theorem pderiv_iterPderiv (α : σ →₀ ℕ) (i : σ) (p : MvPolynomial σ ℝ) :
    pderiv i (iterPderiv α p) = iterPderiv α (pderiv i p) := by
  induction α using induction_add_single with
  | h0 => simp
  | hs α k ih => rw [iterPderiv_add_single, iterPderiv_add_single, pderiv_comm, ih]

theorem iterPderiv_single_add (α : σ →₀ ℕ) (i : σ) (p : MvPolynomial σ ℝ) :
    iterPderiv (α + single i 1) p = iterPderiv α (pderiv i p) := by
  rw [iterPderiv_add_single, pderiv_iterPderiv]

/-- The coefficients of `∂^α p` are positive multiples of those of `p`. -/
theorem exists_coeff_iterPderiv (α m : σ →₀ ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : MvPolynomial σ ℝ, (iterPderiv α p).coeff m = c * p.coeff (m + α) := by
  induction α using induction_add_single generalizing m with
  | h0 => exact ⟨1, one_pos, fun p => by simp⟩
  | hs α i ih =>
    obtain ⟨c, hc, h⟩ := ih (m + single i 1)
    refine ⟨c * ((m i : ℝ) + 1), by positivity, fun p => ?_⟩
    rw [iterPderiv_add_single, coeff_pderiv, h, add_assoc, add_comm (single i 1) α]
    ring

theorem coeff_iterPderiv_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m)
    (α m : σ →₀ ℕ) : 0 ≤ (iterPderiv α p).coeff m := by
  obtain ⟨c, hc, h⟩ := exists_coeff_iterPderiv α m
  rw [h]
  exact mul_nonneg hc.le (hp _)

private theorem coeff_pderiv_nonneg' {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m) (i : σ)
    (m : σ →₀ ℕ) : 0 ≤ (pderiv i p).coeff m := by
  rw [← iterPderiv_single]
  exact coeff_iterPderiv_nonneg hp _ m

theorem mem_support_iterPderiv {p : MvPolynomial σ ℝ} {α m : σ →₀ ℕ} :
    m ∈ (iterPderiv α p).support ↔ m + α ∈ p.support := by
  obtain ⟨c, hc, h⟩ := exists_coeff_iterPderiv α m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, h, mul_ne_zero_iff,
    and_iff_right hc.ne']

theorem isHomogeneous_iterPderiv {p : MvPolynomial σ ℝ} {N : ℕ} (hp : p.IsHomogeneous N)
    (α : σ →₀ ℕ) : (iterPderiv α p).IsHomogeneous (N - α.degree) := by
  induction α using induction_add_single with
  | h0 => simpa using hp
  | hs α i ih =>
    rw [iterPderiv_add_single, map_add, degree_single, ← Nat.sub_sub]
    exact ih.pderiv

theorem coeff_shiftOp_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m) {θ : ℝ}
    (hθ : 0 ≤ θ) (i j : σ) (m : σ →₀ ℕ) : 0 ≤ (shiftOp θ i j p).coeff m := by
  classical
  rw [shiftOp, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_smul, smul_eq_mul,
    coeff_X_mul']
  refine add_nonneg (hp m) (mul_nonneg hθ ?_)
  split_ifs
  · exact coeff_pderiv_nonneg' hp j _
  · exact le_rfl

theorem pderiv_X_mul_of_ne {i k : σ} (h : k ≠ i) (r : MvPolynomial σ ℝ) :
    pderiv k (X i * r) = X i * pderiv k r := by
  classical
  simp [pderiv_X, Ne.symm h]

theorem pderiv_X_mul_self (i : σ) (r : MvPolynomial σ ℝ) :
    pderiv i (X i * r) = r + X i * pderiv i r := by
  classical
  simp [pderiv_X, add_comm]

/-- A coefficient of `∂_b ∂_a p` witnessing that it is nonzero. -/
theorem pderiv_pderiv_ne_zero {p : MvPolynomial σ ℝ} {γ : σ →₀ ℕ} (hγ : γ ∈ p.support)
    {a b : σ} (ha : 1 ≤ γ a) (hb : 1 ≤ (γ - single a 1 : σ →₀ ℕ) b) :
    pderiv b (pderiv a p) ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff (γ - single a 1 - single b 1)) h
  simp only [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [
    tsub_add_cancel_of_le (single_le_iff.2 hb), tsub_add_cancel_of_le (single_le_iff.2 ha)]
    at this
  have hc : p.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.1 hγ
  simp only [mul_eq_zero, hc, false_or] at this
  rcases this with h2 | h2 <;> norm_cast at h2

end IterPderiv

/-! ### Exchange properties of supports -/

section Exchange

variable {σ : Type*}

/-- The **symmetric exchange property** of a set `J ⊆ ℕ^σ` (Brändén and Huh, *Lorentzian
polynomials*, Ann. of Math. 192 (2020), Section 2.1): for `α, β ∈ J` and `i` with `βᵢ < αᵢ` there
is `j` with `αⱼ < βⱼ`, `α - eᵢ + eⱼ ∈ J` and `β - eⱼ + eᵢ ∈ J`. M-convex sets have it. -/
def HasSymmExchange (J : Set (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ J, ∀ β ∈ J, ∀ i, β i < α i →
    ∃ j, α j < β j ∧ α - single i 1 + single j 1 ∈ J ∧ β - single j 1 + single i 1 ∈ J

theorem exchange_add_comm {α γ : σ →₀ ℕ} {i j : σ} (hi : 1 ≤ α i) :
    α - single i 1 + single j 1 + γ = α + γ - single i 1 + single j 1 := by
  classical
  ext k
  simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, single_apply]
  split_ifs with h1 h2 h2 <;> subst_vars <;> omega

theorem HasSymmExchange.contract {J : Set (σ →₀ ℕ)} (h : HasSymmExchange J) (γ : σ →₀ ℕ) :
    HasSymmExchange {α | α + γ ∈ J} := by
  classical
  intro α hα β hβ i hi
  obtain ⟨j, hj, h1, h2⟩ := h _ hα _ hβ i (by simpa using hi)
  simp only [Finsupp.coe_add, Pi.add_apply, add_lt_add_iff_right] at hj
  refine ⟨j, hj, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, exchange_add_comm (by omega : 1 ≤ α i)] using h1
  · simpa only [Set.mem_ofPred_eq, exchange_add_comm (by omega : 1 ≤ β j)] using h2

theorem isMConvex_contract {n : ℕ} {J : Set (Fin n →₀ ℕ)} (h : IsMConvex J)
    (γ : Fin n →₀ ℕ) : IsMConvex {α | α + γ ∈ J} := by
  intro α hα β hβ i hi
  obtain ⟨j, hj, h1⟩ := h _ hα _ hβ i (by simpa using hi)
  simp only [Finsupp.coe_add, Pi.add_apply, add_lt_add_iff_right] at hj
  refine ⟨j, hj, ?_⟩
  simpa only [Set.mem_ofPred_eq, exchange_add_comm (by omega : 1 ≤ α i)] using h1

theorem support_iterPderiv (p : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    ((iterPderiv α p).support : Set (σ →₀ ℕ)) = {m | m + α ∈ (p.support : Set (σ →₀ ℕ))} := by
  ext m
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, mem_support_iterPderiv]

end Exchange

/-! ### Bilinear forms -/

section Bform

variable {σ : Type*} [Fintype σ]

private theorem bform_smul_matrix (H : Matrix σ σ ℝ) (c : ℝ) (u v : σ → ℝ) :
    bform (c • H) u v = c * bform H u v := by
  simp [bform, Matrix.smul_mulVec, dotProduct_smul]

private theorem bform_single_self [DecidableEq σ] (H : Matrix σ σ ℝ) (j : σ) :
    bform H (Pi.single j 1) (Pi.single j 1) = H j j := by
  simp [bform]

theorem AtMostOnePos.smul {H : Matrix σ σ ℝ} (hA : AtMostOnePos H) {c : ℝ} (hc : 0 ≤ c) :
    AtMostOnePos (c • H) := by
  intro u v hu
  simp only [bform_smul_matrix] at hu ⊢
  have hc' : 0 < c := lt_of_le_of_ne hc (by rintro rfl; simp at hu)
  have h := hA u v (pos_of_mul_pos_right hu hc)
  have : c * bform H u u * (c * bform H v v) = c ^ 2 * (bform H u u * bform H v v) := by ring
  rw [this, mul_pow]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- A matrix with at most one positive eigenvalue whose diagonal entry at `j` is nonnegative is
negative semidefinite on the kernel of the linear form `v ↦ vᵀ H eⱼ`, unless that form vanishes. -/
theorem bform_nonpos_of_atMostOnePos [DecidableEq σ] {H : Matrix σ σ ℝ} (hH : H.IsSymm)
    (hA : AtMostOnePos H) {j : σ} (hjj : 0 ≤ H j j) {x : σ → ℝ}
    (hx : bform H x (Pi.single j 1) ≠ 0) {v : σ → ℝ} (hv : bform H v (Pi.single j 1) = 0) :
    bform H v v ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set e : σ → ℝ := Pi.single j 1 with he
  have hee : bform H e e = H j j := bform_single_self H j
  rcases hjj.lt_or_eq with hj | hj
  · have := hA e v (by rwa [hee])
    rw [bform_comm hH e v, hv, hee] at this
    nlinarith
  · set a := bform H x e
    set b := bform H v x
    set c := bform H x x
    set p := bform H v v
    have key : ∀ s : ℝ, p * (2 * s * a + c) ≤ b ^ 2 := by
      intro s
      have h := hA v (s • e + x) hpos
      have h1 : bform H (s • e + x) (s • e + x) = 2 * s * a + c := by
        rw [bform_add_left, bform_add_right, bform_add_right, bform_smul_left, bform_smul_left,
          bform_smul_right, bform_smul_right, hee, ← hj, bform_comm hH e x]
        ring
      have h2 : bform H v (s • e + x) = b := by
        rw [bform_add_right, bform_smul_right, hv]
        ring
      rwa [h1, h2] at h
    have h := key ((b ^ 2 - p * c + 1) / (2 * a * p))
    have : p * (2 * ((b ^ 2 - p * c + 1) / (2 * a * p)) * a + c) = b ^ 2 + 1 := by
      field_simp
      ring
    linarith

end Bform

/-! ### Quadratic forms -/

section Quadratic

variable {n : ℕ}

/-- The Hessian of a quadratic polynomial, computed from its coefficients as `H.hessian`. -/
noncomputable def qHess (p : MvPolynomial (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 2 * p.coeff (single i 2) else p.coeff (single i 1 + single j 1)

theorem hessian_eq_qHess (f : H n 2) : f.hessian = qHess f.1 := rfl

/-- A polynomial is a **Lorentzian quadratic form** if it is homogeneous of degree `2` and belongs
to `L n 2`. -/
def IsLorQuad (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ hp : p ∈ homogeneousSubmodule (Fin n) ℝ 2, (⟨p, hp⟩ : H n 2) ∈ L n 2

theorem isLorQuad_iff_mem {f : H n 2} : IsLorQuad f.1 ↔ f ∈ L n 2 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩

theorem isLorQuad_iff {p : MvPolynomial (Fin n) ℝ} :
    IsLorQuad p ↔ p.IsHomogeneous 2 ∧ (∀ m, 0 ≤ p.coeff m) ∧ AtMostOnePos (qHess p) :=
  ⟨fun ⟨hp, h⟩ => ⟨hp, (mem_L_two_iff _).1 h⟩, fun ⟨hp, h⟩ => ⟨hp, (mem_L_two_iff ⟨p, hp⟩).2 h⟩⟩

theorem qHess_isSymm {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 2) :
    (qHess p).IsSymm :=
  hessian_isSymm ⟨p, hp⟩

theorem bform_qHess_self {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 2) (u : Fin n → ℝ) :
    bform (qHess p) u u = 2 * eval u p :=
  bform_hessian_self ⟨p, hp⟩ u

theorem qHess_smul (c : ℝ) (p : MvPolynomial (Fin n) ℝ) : qHess (c • p) = c • qHess p := by
  ext a b
  simp [qHess, smul_eq_mul, Matrix.smul_apply]
  split_ifs <;> ring

theorem qHess_add (p q : MvPolynomial (Fin n) ℝ) : qHess (p + q) = qHess p + qHess q := by
  ext a b
  simp only [qHess, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> ring

/-- For a quadratic form `p`, `∂ⱼ p (v) = vᵀ H_p eⱼ`. -/
theorem eval_pderiv_eq_bform {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 2)
    (v : Fin n → ℝ) (j : Fin n) : eval v (pderiv j p) = bform (qHess p) v (Pi.single j 1) := by
  have hk : ∀ k, eval v (pderiv k (pderiv j p)) = qHess p k j := fun k => by
    have := congrFun (congrFun (hessAt_eq_hessian ⟨p, hp⟩ v) k) j
    simp only [hessAt, Matrix.of_apply] at this
    exact this
  have e := congrArg (eval v) ((hp.pderiv (i := j)).sum_X_mul_pderiv)
  simp only [map_sum, map_mul, eval_X, hk, Nat.reduceSub, one_smul] at e
  rw [← e, bform, Matrix.mulVec_single_one, dotProduct]
  rfl

/-- **Lemma (a)**: a Lorentzian quadratic form `q` is nonpositive on the kernel of `∂ⱼ q`, unless
`∂ⱼ q = 0`. -/
theorem IsLorQuad.eval_nonpos {q : MvPolynomial (Fin n) ℝ} (hq : IsLorQuad q) {j : Fin n}
    (hj : pderiv j q ≠ 0) {v : Fin n → ℝ} (hv : eval v (pderiv j q) = 0) : eval v q ≤ 0 := by
  obtain ⟨hh, hc, hA⟩ := isLorQuad_iff.1 hq
  obtain ⟨x, hx⟩ : ∃ x, eval x (pderiv j q) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj (MvPolynomial.funext fun x => by simp [h x])
  rw [eval_pderiv_eq_bform hh] at hx hv
  have hjj : 0 ≤ qHess q j j := by
    simp only [qHess]
    exact mul_nonneg zero_le_two (hc _)
  have := bform_nonpos_of_atMostOnePos (qHess_isSymm hh) hA hjj hx hv
  rw [bform_qHess_self hh] at this
  linarith

/-- **Lemma (a)**, Hessian form: for `q ∈ L n 2`, the Hessian `H_q` is negative semidefinite on the
kernel of the linear form `H_q eⱼ` (that is, of `∂ⱼ q`), unless that form vanishes. -/
theorem hessian_nonpos_on_ker {q : H n 2} (hq : q ∈ L n 2) (j : Fin n)
    (hj : q.hessian *ᵥ Pi.single j 1 ≠ 0) {v : Fin n → ℝ}
    (hv : (q.hessian *ᵥ Pi.single j 1) ⬝ᵥ v = 0) : bform q.hessian v v ≤ 0 := by
  obtain ⟨hc, hA⟩ := (mem_L_two_iff q).1 hq
  have hjj : 0 ≤ q.hessian j j := by
    simp only [hessian_eq_qHess, qHess]
    exact mul_nonneg zero_le_two (hc _)
  refine bform_nonpos_of_atMostOnePos (hessian_isSymm q) hA hjj (x := q.hessian *ᵥ Pi.single j 1)
    ?_ (by rw [bform, dotProduct_comm]; exact hv)
  rw [bform]
  exact fun h => hj (dotProduct_self_eq_zero.1 h)

/-- A quadratic form with nonnegative coefficients that is nonpositive on the kernel of `∂ⱼ q`
for some quadratic form `q` is Lorentzian. -/
theorem isLorQuad_of_nonpos_on_ker {g q : MvPolynomial (Fin n) ℝ} (hg : g.IsHomogeneous 2)
    (hc : ∀ m, 0 ≤ g.coeff m) (hq : q.IsHomogeneous 2) (j : Fin n)
    (h : ∀ v, eval v (pderiv j q) = 0 → eval v g ≤ 0) : IsLorQuad g := by
  refine isLorQuad_iff.2 ⟨hg, hc, atMostOnePos_of_nonpos_on_ker (qHess_isSymm hg)
    (qHess q *ᵥ Pi.single j 1) fun v hv => ?_⟩
  rw [bform_qHess_self hg]
  have : eval v (pderiv j q) = 0 := by
    rw [eval_pderiv_eq_bform hq, bform, dotProduct_comm]
    exact hv
  linarith [h v this]

theorem IsLorQuad.smul {q : MvPolynomial (Fin n) ℝ} (hq : IsLorQuad q) {c : ℝ} (hc : 0 ≤ c) :
    IsLorQuad (c • q) := by
  obtain ⟨hh, hco, hA⟩ := isLorQuad_iff.1 hq
  refine isLorQuad_iff.2 ⟨Submodule.smul_mem (homogeneousSubmodule (Fin n) ℝ 2) c hh,
    fun m => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    exact mul_nonneg hc (hco m)
  · rw [qHess_smul]
    exact hA.smul hc

/-- **Lemma (b)**: `(1 + θ wᵢ ∂ⱼ)` preserves Lorentzian quadratic forms for `θ ≥ 0`. -/
theorem IsLorQuad.shiftOp {q : MvPolynomial (Fin n) ℝ} (hq : IsLorQuad q) {θ : ℝ} (hθ : 0 ≤ θ)
    (i j : Fin n) : IsLorQuad (shiftOp θ i j q) := by
  by_cases h0 : pderiv j q = 0
  · simpa [Lorentzian.shiftOp, h0] using hq
  obtain ⟨hh, hc, -⟩ := isLorQuad_iff.1 hq
  refine isLorQuad_of_nonpos_on_ker (isHomogeneous_shiftOp hh θ i j)
    (coeff_shiftOp_nonneg hc hθ i j) hh j fun v hv => ?_
  have : eval v (Lorentzian.shiftOp θ i j q) = eval v q := by
    simp [Lorentzian.shiftOp, smul_eq_C_mul, hv]
  rw [this]
  exact hq.eval_nonpos h0 hv

/-- **Lemma (c)**: if `∂ᵢ C` and `∂ⱼ C` are Lorentzian quadratic forms and `ℓ = ∂ᵢ ∂ⱼ C ≠ 0`, then
`∂ᵢ C + φ ∂ⱼ C + θ wᵢ ℓ` is a Lorentzian quadratic form for `φ, θ ≥ 0`. -/
theorem isLorQuad_pderiv_add {C : MvPolynomial (Fin n) ℝ} {i j : Fin n}
    (hi : IsLorQuad (pderiv i C)) (hj : IsLorQuad (pderiv j C))
    (hℓ : pderiv i (pderiv j C) ≠ 0) {φ θ : ℝ} (hφ : 0 ≤ φ) (hθ : 0 ≤ θ) :
    IsLorQuad (pderiv i C + φ • pderiv j C + θ • (X i * pderiv i (pderiv j C))) := by
  classical
  obtain ⟨hih, hic, -⟩ := isLorQuad_iff.1 hi
  obtain ⟨hjh, hjc, -⟩ := isLorQuad_iff.1 hj
  have hℓh : (X i * pderiv i (pderiv j C)).IsHomogeneous 2 :=
    (isHomogeneous_X ℝ i).mul (hjh.pderiv (i := i))
  refine isLorQuad_of_nonpos_on_ker
    ((hih.add (Submodule.smul_mem (homogeneousSubmodule (Fin n) ℝ 2) φ hjh)).add
      (Submodule.smul_mem (homogeneousSubmodule (Fin n) ℝ 2) θ hℓh)) (fun m => ?_) hjh i
    fun v hv => ?_
  · simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_smul, smul_eq_mul]
    refine add_nonneg (add_nonneg (hic m) (mul_nonneg hφ (hjc m))) (mul_nonneg hθ ?_)
    rw [coeff_X_mul']
    split_ifs
    · exact coeff_pderiv_nonneg' hjc i _
    · exact le_rfl
  · have h1 : eval v (pderiv j C) ≤ 0 := hj.eval_nonpos hℓ hv
    have h2 : eval v (pderiv i C) ≤ 0 :=
      hi.eval_nonpos (j := j) (by rwa [pderiv_comm]) (by rwa [pderiv_comm])
    simp only [smul_eq_C_mul, map_add, map_mul, eval_C, eval_X, hv, mul_zero, add_zero]
    nlinarith

/-- Closedness of the Lorentzian quadratic forms along a ray: if `A + s B` is Lorentzian for every
`s > 0`, so is `A`. -/
theorem isLorQuad_of_forall_pos {A B : MvPolynomial (Fin n) ℝ} (hA : A.IsHomogeneous 2)
    (h : ∀ s : ℝ, 0 < s → IsLorQuad (A + s • B)) : IsLorQuad A := by
  refine isLorQuad_iff.2 ⟨hA, fun m => ?_, ?_⟩
  · have ht : Tendsto (fun s : ℝ => A.coeff m + s * B.coeff m) (𝓝[>] 0) (𝓝 (A.coeff m)) := by
      refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      fun_prop
    refine isClosed_Ici.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => ?_)
    have := (isLorQuad_iff.1 (h s hs)).2.1 m
    simpa using this
  · have ht : Tendsto (fun s : ℝ => qHess A + s • qHess B) (𝓝[>] 0) (𝓝 (qHess A)) := by
      refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      fun_prop
    refine isClosed_atMostOnePos.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => ?_)
    have := (isLorQuad_iff.1 (h s hs)).2.2
    rwa [qHess_add, qHess_smul] at this

end Quadratic

/-! ### Leibniz rules for `∂^α (wᵢ q)` -/

section Leibniz

variable {σ : Type*}

theorem iterPderiv_X_mul_of_eq_zero {α : σ →₀ ℕ} {i : σ} (hα : α i = 0)
    (q : MvPolynomial σ ℝ) : iterPderiv α (X i * q) = X i * iterPderiv α q := by
  induction α using induction_add_single with
  | h0 => simp
  | hs α k ih =>
    have hk : k ≠ i := by
      rintro rfl
      simp at hα
    have h : α i = 0 := by simpa [single_apply, hk] using hα
    rw [iterPderiv_add_single, ih h, pderiv_X_mul_of_ne hk, iterPderiv_add_single]

theorem iterPderiv_add_single_X_mul (β : σ →₀ ℕ) (i : σ) (q : MvPolynomial σ ℝ) :
    iterPderiv (β + single i 1) (X i * q) =
      X i * iterPderiv (β + single i 1) q + ((β i : ℝ) + 1) • iterPderiv β q := by
  classical
  induction β using induction_add_single with
  | h0 => simp [iterPderiv_single, add_comm]
  | hs β k ih =>
    have hA : ∀ p, iterPderiv (β + single k 1 + single i 1) p =
        pderiv k (iterPderiv (β + single i 1) p) := fun p => by
      rw [add_right_comm, iterPderiv_add_single]
    have hB : pderiv k (iterPderiv β q) = iterPderiv (β + single k 1) q :=
      (iterPderiv_add_single β k q).symm
    rw [hA, hA, ih, map_add, Derivation.map_smul, ← hB]
    by_cases hk : k = i
    · subst hk
      rw [pderiv_X_mul_self]
      simp only [Finsupp.coe_add, Pi.add_apply, single_eq_same, Nat.cast_add, Nat.cast_one, hB]
      module
    · rw [pderiv_X_mul_of_ne hk]
      simp [hk, hB]

end Leibniz

/-! ### The degenerate cubic case -/

section Degenerate

variable {n : ℕ}

/-- The partial derivatives of `(1 + s wᵢ ∂_{i'}) C` are Lorentzian quadratic forms when those of
`C` are and `∂ᵢ ∂_{i'} C ≠ 0`. -/
theorem isLorQuad_pderiv_shiftOp {C : MvPolynomial (Fin n) ℝ} (hd : ∀ k, IsLorQuad (pderiv k C))
    {i i' : Fin n} (hii' : pderiv i (pderiv i' C) ≠ 0) {s : ℝ} (hs : 0 ≤ s) (k : Fin n) :
    IsLorQuad (pderiv k (shiftOp s i i' C)) := by
  by_cases hk : k = i
  · subst hk
    have e : pderiv k (shiftOp s k i' C) =
        pderiv k C + s • pderiv i' C + s • (X k * pderiv k (pderiv i' C)) := by
      rw [shiftOp, map_add, Derivation.map_smul, pderiv_X_mul_self, smul_add, add_assoc]
    rw [e]
    exact isLorQuad_pderiv_add (hd k) (hd i') hii' hs hs
  · have e : pderiv k (shiftOp s i i' C) = shiftOp s i i' (pderiv k C) := by
      rw [shiftOp, shiftOp, map_add, Derivation.map_smul, pderiv_X_mul_of_ne hk, pderiv_comm k i']
    rw [e]
    exact (hd k).shiftOp hs i i'

/-- **The degenerate case of Proposition 2.7** (Brändén and Huh, *Lorentzian polynomials*,
Ann. of Math. 192 (2020), proof of Proposition 2.7): if `C` is a cubic form whose partial
derivatives are Lorentzian quadratic forms, whose support has the symmetric exchange property, and
with `∂ᵢ ∂ⱼ C = 0`, then `∂ᵢ C + φ ∂ⱼ C` is a Lorentzian quadratic form for `φ ≥ 0`. -/
theorem isLorQuad_pderiv_add_of_eq_zero {C : MvPolynomial (Fin n) ℝ} (hC : C.IsHomogeneous 3)
    (hd : ∀ k, IsLorQuad (pderiv k C)) (hsymm : HasSymmExchange (C.support : Set (Fin n →₀ ℕ)))
    {i j : Fin n} (hij : pderiv i (pderiv j C) = 0) {φ : ℝ} (hφ : 0 ≤ φ) :
    IsLorQuad (pderiv i C + φ • pderiv j C) := by
  classical
  by_cases hij' : i = j
  · subst hij'
    rw [show pderiv i C + φ • pderiv i C = (1 + φ) • pderiv i C by rw [add_smul, one_smul]]
    exact (hd i).smul (by linarith)
  by_cases hi0 : pderiv i C = 0
  · rw [hi0, zero_add]
    exact (hd j).smul hφ
  by_cases hj0 : pderiv j C = 0
  · rw [hj0, smul_zero, add_zero]
    exact hd i
  have hex : ∀ k, pderiv k C ≠ 0 → ∃ α ∈ C.support, 1 ≤ α k := by
    intro k hk
    obtain ⟨m, hm⟩ := ne_zero_iff.1 hk
    rw [coeff_pderiv] at hm
    exact ⟨m + single k 1, MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm), by simp⟩
  obtain ⟨α, hα, hαi⟩ := hex i hi0
  obtain ⟨β, hβ, hβj⟩ := hex j hj0
  -- no monomial of `C` is divisible by `wᵢ wⱼ`
  have hno : ∀ γ ∈ C.support, 1 ≤ γ i → 1 ≤ γ j → False := by
    intro γ hγ h1 h2
    refine pderiv_pderiv_ne_zero hγ h1 (b := j) ?_ (by rw [pderiv_comm]; exact hij)
    simpa [single_apply, hij'] using h2
  have hαj : α j = 0 := by
    by_contra h
    exact hno α hα hαi (Nat.one_le_iff_ne_zero.2 h)
  have hβi : β i = 0 := by
    by_contra h
    exact hno β hβ (Nat.one_le_iff_ne_zero.2 h) hβj
  obtain ⟨k, hk, hk1, hk2⟩ := hsymm α hα β hβ i (by omega)
  have hkj : j = k := by
    by_contra hkj
    replace hkj : k ≠ j := Ne.symm hkj
    have hki : k ≠ i := by
      rintro rfl
      omega
    refine hno _ hk2 ?_ ?_
    · simp [hki]
    · simp [hkj, hij']
      omega
  subst hkj
  -- `α - eᵢ` has a positive entry `i'`
  have hne : α - single i 1 ≠ 0 := by
    intro h
    have e : α = single i 1 := by
      rw [← tsub_add_cancel_of_le (single_le_iff.2 hαi), h, zero_add]
    have := hC.coeff_eq_zero (d := single i 1) (by simp)
    rw [← e] at this
    exact (MvPolynomial.mem_support_iff.1 hα) this
  obtain ⟨i', hi'⟩ : ∃ i', (α - single i 1 : Fin n →₀ ℕ) i' ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  have hii' : pderiv i (pderiv i' C) ≠ 0 := by
    rw [pderiv_comm]
    exact pderiv_pderiv_ne_zero hα hαi (Nat.one_le_iff_ne_zero.2 hi')
  have hji' : pderiv j (pderiv i' C) ≠ 0 := by
    rw [pderiv_comm]
    refine pderiv_pderiv_ne_zero hk1 ?_ ?_
    · simp [hij']
    · rw [add_tsub_cancel_right]
      exact Nat.one_le_iff_ne_zero.2 hi'
  -- the family `∂ᵢ (h_s + φ wᵢ ∂ⱼ h_s)` with `h_s = (1 + s wᵢ ∂_{i'}) C`
  set T : MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ := fun p =>
    pderiv i p + φ • pderiv j p + φ • (X i * pderiv i (pderiv j p)) with hT
  have hTlin : ∀ (s : ℝ) (p q : MvPolynomial (Fin n) ℝ), T (p + s • q) = T p + s • T q := by
    intro s p q
    simp only [hT, map_add, Derivation.map_smul, mul_add, mul_smul_comm, smul_add]
    module
  have hTC : T C = pderiv i C + φ • pderiv j C := by simp [hT, hij]
  obtain ⟨hih, -, -⟩ := isLorQuad_iff.1 (hd i)
  obtain ⟨hjh, -, -⟩ := isLorQuad_iff.1 (hd j)
  rw [← hTC]
  refine isLorQuad_of_forall_pos (B := T (X i * pderiv i' C))
    (by rw [hTC]; exact hih.add (Submodule.smul_mem (homogeneousSubmodule (Fin n) ℝ 2) φ hjh))
    fun s hs => ?_
  rw [← hTlin]
  have hdk := isLorQuad_pderiv_shiftOp hd hii' hs.le
  have h3 : pderiv i (pderiv j (pderiv i' C)) = 0 := by
    rw [pderiv_comm j i', pderiv_comm i i', hij, map_zero]
  have hℓ : pderiv i (pderiv j (shiftOp s i i' C)) ≠ 0 := by
    have e : pderiv i (pderiv j (shiftOp s i i' C)) = s • pderiv j (pderiv i' C) := by
      simp only [shiftOp, map_add, Derivation.map_smul, pderiv_X_mul_of_ne (Ne.symm hij'),
        pderiv_X_mul_self, h3, hij, mul_zero, add_zero, zero_add]
    rw [e]
    exact smul_ne_zero hs.ne' hji'
  exact isLorQuad_pderiv_add (hdk i) (hdk j) hℓ hφ hφ

end Degenerate

/-! ### Unwinding the definition of `L` -/

section Unwind

variable {n : ℕ}

/-- `∂^α f` for `f ∈ H n (d + m)` and `|α| = d`, as an element of `H n m`. -/
noncomputable def iterPderivH {d m : ℕ} (α : Fin n →₀ ℕ) (hα : α.degree = d) (f : H n (d + m)) :
    H n m :=
  ⟨iterPderiv α f.1, by
    have := isHomogeneous_iterPderiv ((mem_homogeneousSubmodule _ _).1 f.2) α
    rwa [hα, Nat.add_sub_cancel_left] at this⟩

@[simp]
theorem iterPderivH_val {d m : ℕ} (α : Fin n →₀ ℕ) (hα : α.degree = d) (f : H n (d + m)) :
    (iterPderivH α hα f).1 = iterPderiv α f.1 :=
  rfl

theorem iterPderivH_mem_L_two_iff {d : ℕ} (α : Fin n →₀ ℕ) (hα : α.degree = d)
    (f : H n (d + 2)) : iterPderivH α hα f ∈ L n 2 ↔ IsLorQuad (iterPderiv α f.1) :=
  isLorQuad_iff_mem.symm

theorem mem_L_add_three_iff {d : ℕ} (f : H n (d + 3)) :
    f ∈ L n (d + 3) ↔
      f ∈ M n (d + 3) ∧ ∀ i, (⟨pderiv i f.1, f.2.pderiv⟩ : H n (d + 2)) ∈ L n (d + 2) :=
  Iff.rfl

/-- `L n (d + 2)` unwound to its quadratic derivatives, as polynomials. -/
theorem mem_L_iff_isLorQuad {d : ℕ} (f : H n (d + 2)) :
    f ∈ L n (d + 2) ↔ (∀ m, 0 ≤ f.1.coeff m) ∧
      (1 ≤ d → IsMConvex (f.1.support : Set (Fin n →₀ ℕ))) ∧
      ∀ α : Fin n →₀ ℕ, α.degree = d → IsLorQuad (iterPderiv α f.1) := by
  induction d with
  | zero =>
    constructor
    · intro hf
      refine ⟨((mem_L_two_iff f).1 hf).1, fun h => absurd h (by omega), fun α hα => ?_⟩
      rw [(degree_eq_zero_iff α).1 hα, iterPderiv_zero]
      exact isLorQuad_iff_mem.2 hf
    · rintro ⟨-, -, h⟩
      exact isLorQuad_iff_mem.1 (by simpa using h 0 (by simp))
  | succ d ih =>
    refine (mem_L_add_three_iff f).trans ⟨fun ⟨hM, hd⟩ => ⟨hM.2, fun _ => hM.1, fun α hα => ?_⟩,
      fun ⟨hc, hM, hq⟩ => ⟨⟨hM (by omega), hc⟩, fun i => (ih _).2 ⟨coeff_pderiv_nonneg' hc i,
        fun hd => ?_, fun α hα => ?_⟩⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra h
        push Not at h
        have h0 : α = 0 := Finsupp.ext fun a => by simp [h a]
        rw [h0] at hα
        simp at hα
      obtain ⟨β, rfl⟩ : ∃ β, α = β + single i 1 :=
        ⟨α - single i 1,
          (tsub_add_cancel_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
      rw [iterPderiv_single_add]
      exact ((ih ⟨pderiv i f.1, f.2.pderiv⟩).1 (hd i)).2.2 β
        (by rw [map_add, degree_single] at hα; omega)
    · change IsMConvex ((pderiv i f.1).support : Set (Fin n →₀ ℕ))
      rw [← iterPderiv_single, support_iterPderiv]
      exact isMConvex_contract (hM (by omega)) _
    · change IsLorQuad (iterPderiv α (pderiv i f.1))
      rw [← iterPderiv_single_add]
      exact hq _ (by rw [map_add, degree_single, hα])

/-- **Unwound definition of `L`** (Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192
(2020), Definition 2.6): `f ∈ L n (d + 2)` if and only if `f` has nonnegative coefficients, lies in
`M n (d + 2)` when `d ≥ 1`, and all its derivatives `∂^α f` with `|α| = d` lie in `L n 2`. -/
theorem mem_L_add_two_iff {d : ℕ} (f : H n (d + 2)) :
    f ∈ L n (d + 2) ↔ (∀ m, 0 ≤ f.1.coeff m) ∧ (1 ≤ d → f ∈ M n (d + 2)) ∧
      ∀ (α : Fin n →₀ ℕ) (hα : α.degree = d), iterPderivH α hα f ∈ L n 2 := by
  rw [mem_L_iff_isLorQuad]
  simp only [iterPderivH_mem_L_two_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun hd => ⟨h2 hd, h1⟩, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun hd => (h2 hd).1, h3⟩⟩

private theorem continuous_coeff_linearMap {D : ℕ}
    (P : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (m : Fin n →₀ ℕ) :
    Continuous fun f : H n D => (P f.1).coeff m := by
  let _ : TopologicalSpace (homogeneousSubmodule (Fin n) ℝ D) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (homogeneousSubmodule (Fin n) ℝ D) := ⟨rfl⟩
  exact IsModuleTopology.continuous_of_linearMap
    (lcoeff ℝ m ∘ₗ P ∘ₗ (homogeneousSubmodule (Fin n) ℝ D).subtype)

private theorem isClosed_setOf_isLorQuad {D : ℕ}
    (P : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hP : ∀ f : H n D, (P f.1).IsHomogeneous 2) :
    IsClosed {f : H n D | IsLorQuad (P f.1)} := by
  have e : {f : H n D | IsLorQuad (P f.1)} =
      (⋂ m, {f : H n D | 0 ≤ (P f.1).coeff m}) ∩ {f | AtMostOnePos (qHess (P f.1))} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isLorQuad_iff]
    exact ⟨fun h => h.2, fun h => ⟨hP f, h⟩⟩
  rw [e]
  refine (isClosed_iInter fun m => isClosed_le continuous_const
    (continuous_coeff_linearMap P m)).inter (isClosed_atMostOnePos.preimage ?_)
  refine continuous_matrix fun a b => ?_
  exact continuous_if_const _ (fun _ => continuous_const.mul (continuous_coeff_linearMap P _))
    (fun _ => continuous_coeff_linearMap P _)

/-- `L n 2` is closed in `H n 2`. -/
theorem isClosed_L_two : IsClosed (L n 2) := by
  have := isClosed_setOf_isLorQuad (n := n) (D := 2) LinearMap.id fun f => f.2
  simpa only [LinearMap.id_apply, isLorQuad_iff_mem, Set.ofPred_mem_eq] using this

/-- The quadratic-derivative condition of the unwound definition of `L` is closed. -/
theorem isClosed_setOf_iterPderivH_mem_L_two (d : ℕ) :
    IsClosed {f : H n (d + 2) | ∀ (α : Fin n →₀ ℕ) (hα : α.degree = d),
      iterPderivH α hα f ∈ L n 2} := by
  have e : {f : H n (d + 2) | ∀ (α : Fin n →₀ ℕ) (hα : α.degree = d),
      iterPderivH α hα f ∈ L n 2} =
      ⋂ α : Fin n →₀ ℕ, ⋂ (_ : α.degree = d),
        {f : H n (d + 2) | IsLorQuad (iterPderiv α f.1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, iterPderivH_mem_L_two_iff]
  rw [e]
  exact isClosed_iInter fun α => isClosed_iInter fun hα =>
    isClosed_setOf_isLorQuad (iterPderiv α) fun f => (iterPderivH α hα f).2

end Unwind

/-! ### Proposition 2.7 -/

section Shift

variable {n : ℕ}

/-- The quadratic derivatives of `(1 + θ wᵢ ∂ⱼ) f` for `f ∈ L n (d + 2)`, as polynomials. -/
theorem isLorQuad_iterPderiv_shiftOp {d : ℕ} {f : H n (d + 2)} (hf : f ∈ L n (d + 2)) {θ : ℝ}
    (hθ : 0 ≤ θ) (i j : Fin n) (α : Fin n →₀ ℕ) (hα : α.degree = d) :
    IsLorQuad (iterPderiv α (shiftOp θ i j f.1)) := by
  obtain ⟨-, hM, hL⟩ := (mem_L_iff_isLorQuad f).1 hf
  have e : iterPderiv α (shiftOp θ i j f.1) =
      iterPderiv α f.1 + θ • iterPderiv α (X i * pderiv j f.1) := by
    rw [shiftOp, map_add, map_smul]
  rw [e]
  by_cases hαi : α i = 0
  · rw [iterPderiv_X_mul_of_eq_zero hαi, ← pderiv_iterPderiv]
    exact (hL α hα).shiftOp hθ i j
  obtain ⟨β, rfl⟩ : ∃ β, α = β + single i 1 :=
    ⟨α - single i 1, (tsub_add_cancel_of_le (single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hαi))).symm⟩
  have hβ : β.degree + 1 = d := by rw [← hα, map_add, degree_single]
  set C := iterPderiv β f.1 with hC
  have hd : ∀ k, IsLorQuad (pderiv k C) := fun k => by
    rw [hC, pderiv_iterPderiv, ← iterPderiv_single_add]
    exact hL _ (by rw [map_add, degree_single, hβ])
  rw [iterPderiv_add_single_X_mul, iterPderiv_add_single, iterPderiv_add_single,
    ← pderiv_iterPderiv β j f.1, ← hC]
  have e2 : pderiv i C + θ • (X i * pderiv i (pderiv j C) + ((β i : ℝ) + 1) • pderiv j C) =
      pderiv i C + (θ * ((β i : ℝ) + 1)) • pderiv j C + θ • (X i * pderiv i (pderiv j C)) := by
    module
  rw [e2]
  by_cases hℓ : pderiv i (pderiv j C) = 0
  · rw [hℓ, mul_zero, smul_zero, add_zero]
    have hC3 : C.IsHomogeneous 3 := by
      have := isHomogeneous_iterPderiv ((mem_homogeneousSubmodule _ _).1 f.2) β
      rwa [show d + 2 - β.degree = 3 by omega] at this
    have hsymm : HasSymmExchange (C.support : Set (Fin n →₀ ℕ)) := by
      rw [hC, support_iterPderiv]
      refine HasSymmExchange.contract (fun α hα β hβ i h => ?_) β
      exact Matroid.MConvex.IsMConvex.symm_exchange (hM (by omega)) hα hβ h
    exact isLorQuad_pderiv_add_of_eq_zero hC3 hd hsymm hℓ (by positivity)
  · exact isLorQuad_pderiv_add (hd i) (hd j) hℓ (by positivity) hθ

/-- **The quadratic derivatives in Proposition 2.7** (Brändén and Huh, *Lorentzian polynomials*,
Ann. of Math. 192 (2020)): if `f ∈ L n (d + 2)`, `θ ≥ 0` and `g = (1 + θ wᵢ ∂ⱼ) f`, then
`∂^α g ∈ L n 2` for every `α` with `|α| = d`. -/
theorem quadDeriv_shift {d : ℕ} {f : H n (d + 2)} (hf : f ∈ L n (d + 2)) {θ : ℝ} (hθ : 0 ≤ θ)
    (i j : Fin n) {g : H n (d + 2)} (hg : g.1 = shiftOp θ i j f.1) :
    ∀ (α : Fin n →₀ ℕ) (hα : α.degree = d), iterPderivH α hα g ∈ L n 2 := fun α hα => by
  rw [iterPderivH_mem_L_two_iff, hg]
  exact isLorQuad_iterPderiv_shiftOp hf hθ i j α hα

/-- Proposition 2.7 given the M-convexity of `(1 + θ wᵢ ∂ⱼ) f` (Lemma 2.8). -/
theorem mem_L_of_shift {d : ℕ} {f : H n (d + 2)} (hf : f ∈ L n (d + 2)) {θ : ℝ} (hθ : 0 ≤ θ)
    (i j : Fin n) {g : H n (d + 2)} (hg : g.1 = shiftOp θ i j f.1) (hgM : g ∈ M n (d + 2)) :
    g ∈ L n (d + 2) :=
  (mem_L_add_two_iff g).2 ⟨hgM.2, fun _ => hgM, quadDeriv_shift hf hθ i j hg⟩

theorem pderiv_eq_zero_of_isHomogeneous_zero {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : p.IsHomogeneous 0) (j : σ) : pderiv j p = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous σ).2 hp), pderiv_C]

/-- A linear form with nonnegative coefficients is stable. -/
theorem isStable_of_isHomogeneous_one {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 1)
    (hc : ∀ m, 0 ≤ p.coeff m) : IsStable p := by
  by_cases h0 : p = 0
  · exact Or.inl h0
  refine Or.inr fun z hz => ?_
  set c : Fin n → ℝ := fun k => (pderiv k p).coeff 0 with hcdef
  have he : p = ∑ k, X k * C (c k) := by
    have h := hp.sum_X_mul_pderiv
    rw [one_smul] at h
    conv_lhs => rw [← h]
    exact Finset.sum_congr rfl fun k _ => congrArg (X k * ·)
      (totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp.pderiv))
  have hc0 : ∀ k, 0 ≤ c k := fun k => coeff_pderiv_nonneg' hc k 0
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (by rw [he]; simp [hall])
  rw [he] at hz
  have him := congrArg Complex.im hz
  simp only [map_sum, map_mul, aeval_X, aeval_C, Function.comp_apply, Complex.im_sum,
    Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
    zero_add, Complex.zero_im] at him
  have hpos : 0 < ∑ k, (z k : ℂ).im * c k :=
    Finset.sum_pos' (fun k _ => mul_nonneg (z k).im_pos.le (hc0 k))
      ⟨k, Finset.mem_univ _, mul_pos (z k).im_pos (lt_of_le_of_ne (hc0 k) (Ne.symm hk))⟩
  linarith

/-- **Proposition 2.7** (Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020)): if
`f ∈ L n d`, then `(1 + θ wᵢ ∂ⱼ) f ∈ L n d` for every `θ ≥ 0`. -/
theorem shiftOpH_mem_L {d : ℕ} {f : H n d} (hf : f ∈ L n d) {θ : ℝ} (hθ : 0 ≤ θ) (i j : Fin n) :
    shiftOpH θ i j f ∈ L n d := by
  rcases d with _ | _ | d
  · have : shiftOpH θ i j f = f := Subtype.ext <| by
      rw [shiftOpH_apply_val, shiftOp,
        pderiv_eq_zero_of_isHomogeneous_zero ((mem_homogeneousSubmodule _ _).1 f.2), mul_zero,
        smul_zero, add_zero]
    rwa [this]
  · exact ⟨isStable_of_isHomogeneous_one (shiftOpH θ i j f).2
      (by rw [shiftOpH_apply_val]; exact coeff_shiftOp_nonneg hf.2 hθ i j),
      by rw [shiftOpH_apply_val]; exact coeff_shiftOp_nonneg hf.2 hθ i j⟩
  · rcases d with _ | d
    · exact isLorQuad_iff_mem.1 ((isLorQuad_iff_mem.2 hf).shiftOp hθ i j)
    · exact mem_L_of_shift hf hθ i j (shiftOpH_apply_val θ i j f) (shiftOpH_mem_M hf.1 hθ i j)

end Shift

end MathlibExt.Combinatorics.Lorentzian
