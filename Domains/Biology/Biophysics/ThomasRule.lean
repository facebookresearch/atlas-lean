/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.GlobalUnivalenceNewton
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multistationarity requires a positive circuit (Thomas' rule)

For a real `n × n` matrix `A`, the interaction graph `G(A)` has vertices `1, …, n` and an edge
`j → i` exactly when `A_{ij} ≠ 0`, with the sign of `A_{ij}`. A circuit is positive if the
product of the signs of its edges is `+1`. For `I ⊆ {1, …, n}`, `τ_I A` changes the sign of the
entries `A_{ij}` with `i ∈ I`, and for a permutation `σ`, `σ A` is the left product
`(σ⁻¹).permMatrix ℝ * A` (entries `(σ A)_{ij} = A_{σ⁻¹(i), j}`), so that `G(σ A)` replaces each
edge `j → i` by `j → σ(i)`.

Let `Ω = ∏_i Ω_i ⊆ ℝ^n` be a product of open intervals, and let `F : Ω → ℝ^n` be differentiable,
with Jacobian matrix `J(a) = (∂F_i/∂x_j (a))`. A zero `a` of `F` is nondegenerate if
`det J(a) ≠ 0`.

**Soulé's Theorem 1**, not yet proved here: if `Ω` is open and `F` has at least two
nondegenerate zeros in `Ω`, then for every `I ⊆ {1, …, n}` and every permutation `σ` there is
`a ∈ Ω` such that the interaction graph of `σ τ_I J(a)` has a positive circuit. In particular
(`I = ∅`, `σ = id`), `G(a)` has a positive circuit for some `a ∈ Ω` (Thomas' conjecture). It
stays a `theorem_wanted` in `WantedExt.Biology.Biophysics.ThomasRuleWanted`, which imports this
module for `tauSign`, `permRows`, `HasPositiveCircuit`, `jacobian` and `IsNondegenerateZero`.

**Theorem 1′** (Soulé 2003, proved below as `eq_of_principalMinors_nonneg`): if, for every
`a ∈ Ω`, all principal minors of `-J(a)` are nonnegative, then `F` has at most one nondegenerate
zero in `Ω`. Proved via `MetaMathlibExt.eq_of_eq_of_mem_pi` (Gale and Nikaido's global
univalence theorem) applied to `-F + ε • id` for `ε > 0` (a strict P-matrix Jacobian by
`Matrix.IsP0Matrix.add_smul_one_isPMatrix`, hence injective), combined with a Newton/Brouwer
local existence argument (`MetaMathlibExt.exists_zero_near_of_nondegenerate`) producing, for a
shared small enough `ε`, genuine zeros of `-F + ε • id` in two disjoint balls around any two
claimed distinct nondegenerate zeros of `F` — contradicting that map's injectivity. This
replaces the degree argument in the proof of Proposition 1 of C. Soulé, *Graphic requirements
for multistationarity* (arXiv:q-bio/0403033v1, §3.3, p. 11).

Circuits are stated with distinct vertices (the circuits of permutation cycles used in the
source's proof); since the source's circuits may repeat vertices, this is the stronger reading.
The intervals `Ω_i` may be unbounded.

## Main definitions

* `tauSign`, `permRows`, `HasPositiveCircuit`, `jacobian`, `IsNondegenerateZero`: moved
  unchanged from `WantedExt.Biology.Biophysics.ThomasRuleWanted`, which still needs them for
  Soulé's Theorem 1 (not proved here).

## Main results

* `eq_of_principalMinors_nonneg`: Theorem 1′.

## References

* C. Soulé, *Graphic requirements for multistationarity*, ComPlexUs 1 (2003) 123–133,
  Sections 1–3, Theorems 1 and 1′ (arXiv:q-bio/0403033).
* D. Gale and H. Nikaido, *The Jacobian matrix and global univalence of mappings*,
  Math. Ann. 159 (1965) 81–93.
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace WantedExt.Biology.Biophysics.ThomasRuleWanted

variable {n : ℕ}

/-- `τ_I A`: change the sign of every entry `A_{ij}` with `i ∈ I`. -/
def tauSign (I : Finset (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ I then -A i j else A i j

/-- `σ A`: the left product `(σ⁻¹).permMatrix ℝ * A` under Mathlib's permutation-matrix convention,
with entries `(permRows σ A) i j = A (σ⁻¹ i) j` (equivalently `(σ A)_{σ(i) j} = A_{ij}`), so that
its interaction graph replaces each edge `j → i` of `G(A)` by `j → σ(i)`. -/
def permRows (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => A (σ.symm i) j

/-- The interaction graph of `A` has a positive circuit: there are distinct vertices
`v_0, …, v_k` such that each `v_m → v_{m+1}` (indices modulo `k + 1`) is an edge, that is
`A_{v_{m+1} v_m} ≠ 0`, and the product of the signs of these edges is `+1`; equivalently the
product of the entries `A_{v_{m+1} v_m}` is positive. -/
def HasPositiveCircuit (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (k : ℕ) (v : Fin (k + 1) → Fin n), Function.Injective v ∧
    0 < ∏ m, A (v (m + 1)) (v m)

/-- The Jacobian matrix `J(a)_{ij} = ∂F_i/∂x_j (a)` of `F : ℝ^n → ℝ^n` at a point `a` where `F` is
differentiable (`fderiv` is `0` elsewhere). -/
noncomputable def jacobian (F : (Fin n → ℝ) → Fin n → ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => fderiv ℝ F a (Pi.single j 1) i

/-- `a` is a nondegenerate zero of `F`: `F a = 0` and `det J(a) ≠ 0`. -/
def IsNondegenerateZero (F : (Fin n → ℝ) → Fin n → ℝ) (a : Fin n → ℝ) : Prop :=
  F a = 0 ∧ (jacobian F a).det ≠ 0

-- `jacobian F a` agrees with `MetaMathlibExt.jacobianMatrix F a` wherever `F` is differentiable
-- at `a` (`MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt`): both are
-- `fun i j => fderiv ℝ F a (Pi.single j 1) i` there.
private theorem jacobian_eq_jacobianMatrix {F : (Fin n → ℝ) → Fin n → ℝ} {a : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F a) :
    jacobian F a = MetaMathlibExt.jacobianMatrix F a := by
  funext i j
  exact (MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt F a hF i j).symm

-- A matrix all of whose `Finset`-indexed principal minors are nonnegative is a P₀-matrix in
-- the general (arbitrary injective map) sense used by `MetaMathlibExt.eq_of_eq_of_mem_pi`.
private theorem isP0Matrix_of_forall_finset {ι : Type} [DecidableEq ι]
    {A : Matrix ι ι ℝ}
    (h : ∀ I : Finset ι, 0 ≤ (A.submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι))).det) :
    IsP0Matrix A := by
  classical
  intro ι' _ _ f hf
  set I : Finset ι := Finset.univ.image f with hI_def
  have hmem : ∀ i : ι', f i ∈ I := fun i => by simp [hI_def]
  set g : ι' → ↥I := fun i => ⟨f i, hmem i⟩ with hg_def
  have hg_inj : Function.Injective g := by
    intro i j hij
    exact hf (congrArg Subtype.val hij)
  have hg_surj : Function.Surjective g := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.2
    exact ⟨i, by simp [hg_def, hi]⟩
  set e : ι' ≃ ↥I := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩ with he_def
  have hmat_eq : (A.submatrix f f) =
      (A.submatrix (fun i : I => (i : ι)) (fun i : I => (i : ι))).submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, he_def, Equiv.ofBijective_apply, hg_def]
  rw [hmat_eq, Matrix.det_submatrix_equiv_self]
  exact h I

-- The Jacobian of `fun x => -F x` at `a` is the negation of `F`'s own Jacobian at `a`, via the
-- chain rule (`HasFDerivAt.neg`).
private theorem jacobianMatrix_neg {F : (Fin n → ℝ) → Fin n → ℝ} {a : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F a) :
    MetaMathlibExt.jacobianMatrix (fun x => -F x) a = -MetaMathlibExt.jacobianMatrix F a := by
  have h1 : HasFDerivAt F (fderiv ℝ F a) a := hF.hasFDerivAt
  have h2 : HasFDerivAt (fun x => -F x) (-(fderiv ℝ F a)) a := h1.neg
  funext i j
  rw [MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt _ a h2.differentiableAt,
    h2.fderiv, Matrix.neg_apply, MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt F a hF]
  simp

-- The Jacobian of `fun x => G x + eps • x` at `a` is `G`'s own Jacobian at `a` plus `eps • 1`,
-- via the chain rule.
private theorem jacobianMatrix_add_smul_id {G : (Fin n → ℝ) → Fin n → ℝ} {a : Fin n → ℝ}
    (hG : DifferentiableAt ℝ G a) (eps : ℝ) :
    MetaMathlibExt.jacobianMatrix (fun x => G x + eps • x) a =
      MetaMathlibExt.jacobianMatrix G a + eps • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have h1 : HasFDerivAt G (fderiv ℝ G a) a := hG.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin n → ℝ => eps • x)
      (eps • ContinuousLinearMap.id ℝ (Fin n → ℝ)) a :=
    ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).hasFDerivAt (x := a)).const_smul eps
  have h4 : HasFDerivAt (fun x => G x + eps • x)
      (fderiv ℝ G a + eps • ContinuousLinearMap.id ℝ (Fin n → ℝ)) a := h1.add h2
  funext i j
  rw [MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt _ a h4.differentiableAt, h4.fderiv]
  have hval : ((fderiv ℝ G a + eps • ContinuousLinearMap.id ℝ (Fin n → ℝ))
      (Pi.single j (1:ℝ))) i =
      MetaMathlibExt.jacobianMatrix G a i j + eps * ((Pi.single j (1:ℝ) : Fin n → ℝ) i) := by
    rw [MetaMathlibExt.jacobianMatrix_apply_of_differentiableAt G a hG]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, Pi.add_apply, smul_eq_mul]
  rw [hval, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- **Nonnegative principal minors force at most one nondegenerate zero** (Soulé 2003,
Theorem 1′). Let `Ω = ∏_i Ω_i` be a product of open intervals and let `F : ℝ^n → ℝ^n` be
differentiable at every point of `Ω`. If, for every `x ∈ Ω`, every principal minor of `-J(x)`
(the determinant of the submatrix on rows and columns `I`, for every `I ⊆ {1, …, n}`) is
nonnegative, then any two nondegenerate zeros of `F` in `Ω` are equal.

Source: C. Soulé, ComPlexUs 1 (2003) 123–133, Theorem 1′. -/
theorem eq_of_principalMinors_nonneg (Ωi : Fin n → Set ℝ) (hopen : ∀ i, IsOpen (Ωi i))
    (hconn : ∀ i, (Ωi i).OrdConnected) {F : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ x ∈ Set.univ.pi Ωi, DifferentiableAt ℝ F x)
    (hminor : ∀ x ∈ Set.univ.pi Ωi, ∀ I : Finset (Fin n),
      0 ≤ ((-jacobian F x).submatrix (fun i : I => (i : Fin n))
        (fun i : I => (i : Fin n))).det)
    {a b : Fin n → ℝ} (ha : a ∈ Set.univ.pi Ωi) (hb : b ∈ Set.univ.pi Ωi)
    (ha0 : IsNondegenerateZero F a) (hb0 : IsNondegenerateZero F b) :
    a = b := by
  by_contra hab
  set Ω : Set (Fin n → ℝ) := Set.univ.pi Ωi with hΩ_def
  have hΩ_open : IsOpen Ω := isOpen_set_pi Set.finite_univ (fun i _ => hopen i)
  obtain ⟨hFa0, hdetFa⟩ := ha0
  obtain ⟨hFb0, hdetFb⟩ := hb0
  set G : (Fin n → ℝ) → Fin n → ℝ := fun x => -F x with hG_def
  have hG_diff : ∀ x ∈ Ω, DifferentiableAt ℝ G x := fun x hx => (hF x hx).neg
  have hGa0 : G a = 0 := by simp [hG_def, hFa0]
  have hGb0 : G b = 0 := by simp [hG_def, hFb0]
  have hJGa : MetaMathlibExt.jacobianMatrix G a = -MetaMathlibExt.jacobianMatrix F a :=
    jacobianMatrix_neg (hF a ha)
  have hJGb : MetaMathlibExt.jacobianMatrix G b = -MetaMathlibExt.jacobianMatrix F b :=
    jacobianMatrix_neg (hF b hb)
  have hdetGa : IsUnit (MetaMathlibExt.jacobianMatrix G a).det := by
    rw [hJGa, Matrix.det_neg]
    apply isUnit_iff_ne_zero.mpr
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    rwa [← jacobian_eq_jacobianMatrix (hF a ha)]
  have hdetGb : IsUnit (MetaMathlibExt.jacobianMatrix G b).det := by
    rw [hJGb, Matrix.det_neg]
    apply isUnit_iff_ne_zero.mpr
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    rwa [← jacobian_eq_jacobianMatrix (hF b hb)]
  have hP0 : ∀ x ∈ Ω, IsP0Matrix (MetaMathlibExt.jacobianMatrix G x) := by
    intro x hx
    rw [jacobianMatrix_neg (hF x hx)]
    apply isP0Matrix_of_forall_finset
    intro I
    have h := hminor x hx I
    rwa [jacobian_eq_jacobianMatrix (hF x hx)] at h
  have hGeps_inj : ∀ eps : ℝ, 0 < eps → ∀ x ∈ Ω, ∀ y ∈ Ω,
      G x + eps • x = G y + eps • y → x = y := by
    intro eps heps x hx y hy hxy
    have hJeps : ∀ z ∈ Ω,
        IsPMatrix (MetaMathlibExt.jacobianMatrix (fun w => G w + eps • w) z) := by
      intro z hz
      rw [jacobianMatrix_add_smul_id (hG_diff z hz) eps]
      exact (hP0 z hz).add_smul_one_isPMatrix heps
    have hGeps_diff : ∀ z ∈ Ω, DifferentiableAt ℝ (fun w => G w + eps • w) z :=
      fun z hz => (hG_diff z hz).add (differentiableAt_id.const_smul eps)
    exact MetaMathlibExt.eq_of_eq_of_mem_pi hconn _ hGeps_diff hJeps x y hx hy hxy
  have hnorm_pos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
  set rmax : ℝ := ‖a - b‖ / 3 with hrmax_def
  have hrmax_pos : 0 < rmax := by positivity
  obtain ⟨ra, hra_mem, eps0a, heps0a_pos, hballa_sub, hzeroa⟩ :=
    MetaMathlibExt.exists_zero_near_of_nondegenerate hΩ_open ha hG_diff hGa0 hdetGa rmax hrmax_pos
  obtain ⟨rb, hrb_mem, eps0b, heps0b_pos, hballb_sub, hzerob⟩ :=
    MetaMathlibExt.exists_zero_near_of_nondegenerate hΩ_open hb hG_diff hGb0 hdetGb rmax hrmax_pos
  set eps : ℝ := min eps0a eps0b with heps_def
  have heps_pos : 0 < eps := lt_min heps0a_pos heps0b_pos
  obtain ⟨xeps, hxeps_mem, hxeps_zero⟩ :=
    hzeroa eps (by rw [abs_of_pos heps_pos]; exact min_le_left _ _)
  obtain ⟨xeps', hxeps'_mem, hxeps'_zero⟩ :=
    hzerob eps (by rw [abs_of_pos heps_pos]; exact min_le_right _ _)
  have hxeps_in_Ω : xeps ∈ Ω := hballa_sub hxeps_mem
  have hxeps'_in_Ω : xeps' ∈ Ω := hballb_sub hxeps'_mem
  have heq : G xeps + eps • xeps = G xeps' + eps • xeps' := by rw [hxeps_zero, hxeps'_zero]
  have hxeps_eq : xeps = xeps' :=
    hGeps_inj eps heps_pos xeps hxeps_in_Ω xeps' hxeps'_in_Ω heq
  have h1 : dist a xeps ≤ ra := by rw [dist_comm]; exact Metric.mem_closedBall.mp hxeps_mem
  have h2' : dist xeps' b ≤ rb := Metric.mem_closedBall.mp hxeps'_mem
  have h2 : dist xeps b ≤ rb := by rw [hxeps_eq]; exact h2'
  have htri : dist a b ≤ dist a xeps + dist xeps b := dist_triangle a xeps b
  have hra_le : ra ≤ rmax := hra_mem.2
  have hrb_le : rb ≤ rmax := hrb_mem.2
  rw [hrmax_def] at hra_le hrb_le
  simp only [dist_eq_norm] at htri h1 h2
  linarith

end WantedExt.Biology.Biophysics.ThomasRuleWanted
