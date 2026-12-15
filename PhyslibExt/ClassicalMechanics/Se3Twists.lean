/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import MathlibExt.ControlTheory.Homogeneous
public import Physlib.ClassicalMechanics.RigidBody.AngularVelocity
public import PhyslibExt.ClassicalMechanics.So3CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lie algebra se(3), spatial twists, and the twist Lie bracket

Angular-first twists are identified with the velocity matrices of rigid-body motions.

## i. Overview

The angular part of a twist uses Physlib's cross-product hat and vee. The linear part is
stored in the last column. The twist bracket is the matrix commutator in these coordinates.
The space and body twists trivialize the derivative of a homogeneous rigid-motion curve
by multiplying by the inverse on the right and left, respectively.

## ii. Key results

- `ClassicalMechanics.RobotKinematics.se3`: the Lie algebra of rigid-motion velocity matrices.
- `ClassicalMechanics.RobotKinematics.twistHatEquiv`: the real-linear hat and vee bijection.
- `ClassicalMechanics.RobotKinematics.twistHat_bracket`: the matrix commutator formula.
- `ClassicalMechanics.RobotKinematics.adMatrix_mulVec`: the six-coordinate bracket formula.
- `ClassicalMechanics.RobotKinematics.spaceTwist_spec` and `bodyTwist_spec`: the two
  rigid-motion trajectory formulas.

## iii. Table of contents

- A. Twist matrices and the Lie bracket
- B. Space and body velocities

## iv. References

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
  University Press, 2017, §3.3.2, (3.68)–(3.72), and §8.2.2, Definition 8.3 and (8.37)–(8.38),
  <https://doi.org/10.1017/9781316661239>.
- R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*,
  CRC Press, 1994, Appendix A, pp. 416–417, <https://doi.org/10.1201/9781315136370>.
-/

@[expose] public section

namespace ClassicalMechanics.RobotKinematics

open ControlTheory (homogeneousMatrix)
open Matrix
open scoped Matrix Matrix.Norms.Elementwise

local notation "Vec₃" => Fin 3 → ℝ
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Rot₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Mat₄" => Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ

/-! ## A. Twist matrices and the Lie bracket -/

/-- A twist `V = (ω, v)` has three angular coordinates followed by three linear coordinates. -/
abbrev Twist := Fin 3 ⊕ Fin 3 → ℝ

/-- The homogeneous velocity blocks `[[A, v], [0, 0]]`, before imposing skew symmetry. -/
def velocityMatrix (A : Mat₃) (v : Vec₃) : Mat₄ :=
  fromBlocks A (replicateCol Unit v) 0 0

/-- The twist hat map is the real-linear map sending `(ω, v)` to `[[[ω], v], [0, 0]]`.
Source: Lynch and Park, *Modern Robotics*, §3.3.2, (3.69)–(3.71). -/
def twistHat : Twist →ₗ[ℝ] Mat₄ where
  toFun V := velocityMatrix (crossProductMatrix (V ∘ Sum.inl)) (V ∘ Sum.inr)
  map_add' V W := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [velocityMatrix, crossProductMatrix] <;> ring
    · rfl
    · simp [velocityMatrix]
    · simp [velocityMatrix]
  map_smul' c V := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [velocityMatrix, crossProductMatrix]
    · rfl
    · simp [velocityMatrix]
    · simp [velocityMatrix]

/-- The angular-first twist bracket is `(ω₁ × ω₂, ω₁ × v₂ + v₁ × ω₂)`.
Source: Lynch and Park, *Modern Robotics*, §8.2.2, Definition 8.3, (8.37). -/
def twistBracket (V W : Twist) : Twist :=
  Sum.elim ((V ∘ Sum.inl) ⨯₃ (W ∘ Sum.inl))
    ((V ∘ Sum.inl) ⨯₃ (W ∘ Sum.inr) + (V ∘ Sum.inr) ⨯₃ (W ∘ Sum.inl))

/-- **The twist bracket is the matrix commutator.** For a twist $\mathcal V=(\omega,v)$ with
$\omega,v\in\mathbb R^3$, let $[\mathcal V]=\begin{bmatrix}[\omega]&v\\0&0\end{bmatrix}$ be its
real $4\times4$ matrix, where $[x]$ is the skew-symmetric $3\times3$ matrix with
$[x]y=x\times y$. For twists $\mathcal V_1=(\omega_1,v_1)$ and $\mathcal V_2=(\omega_2,v_2)$,
the matrix of the twist $(\omega_1\times\omega_2,\ \omega_1\times v_2+v_1\times\omega_2)$ is the
commutator $[\mathcal V_1][\mathcal V_2]-[\mathcal V_2][\mathcal V_1]$.

Source: Murray, Li and Sastry, *A Mathematical Introduction to Robotic Manipulation*,
Appendix A, pp. 416–417, for the commutator; Lynch and Park, *Modern Robotics*, §8.2.2,
p. 289, the calculation before Definition 8.3, for the coordinate identity. -/
lemma twistHat_bracket (V W : Twist) :
    twistHat (twistBracket V W) = twistHat V * twistHat W - twistHat W * twistHat V := by
  have hso := MathlibExt.Physics.so3_crossProduct
  dsimp only at hso
  have hang := hso.2.2.2.1 (V ∘ Sum.inl) (W ∘ Sum.inl)
  have hlin : (V ∘ Sum.inl) ⨯₃ (W ∘ Sum.inr) - (W ∘ Sum.inl) ⨯₃ (V ∘ Sum.inr) =
      (V ∘ Sum.inl) ⨯₃ (W ∘ Sum.inr) + (V ∘ Sum.inr) ⨯₃ (W ∘ Sum.inl) := by
    rw [sub_eq_add_neg, cross_anticomm]
  change velocityMatrix _ _ = velocityMatrix _ _ * velocityMatrix _ _ -
    velocityMatrix _ _ * velocityMatrix _ _
  simp only [Function.comp_def, sub_eq_add_neg] at hang hlin
  simp only [twistBracket, Function.comp_def, Sum.elim_inl, Sum.elim_inr, velocityMatrix,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, ← replicateCol_mulVec,
    crossProductMatrix_mulVec, zero_mulVec, replicateCol_zero, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add, neg_zero]
  congr 1
  · exact hang.symm
  · ext i j
    simpa only [replicateCol_apply, Matrix.add_apply, Matrix.neg_apply, Pi.add_apply, Pi.neg_apply]
      using congrFun hlin.symm i

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Lie algebra se(3).** The real Lie subalgebra of `4 × 4` matrices `[[[ω], v], [0, 0]]`
under the matrix commutator, given by the range of `twistHat`.
Source: Murray, Li and Sastry, *A Mathematical Introduction to Robotic Manipulation*,
Appendix A, §3.1, pp. 416–417. -/
def se3 : LieSubalgebra ℝ Mat₄ where
  toSubmodule := LinearMap.range twistHat
  lie_mem' := by
    rintro A B ⟨V, rfl⟩ ⟨W, rfl⟩
    exact ⟨twistBracket V W, twistHat_bracket V W⟩

/-- **Membership in se(3).** Let $\mathfrak{se}(3)$ be the image of the real-linear map that
sends a twist $(\omega,v)$, with $\omega,v\in\mathbb R^3$, to the real $4\times4$ matrix
$\begin{bmatrix}[\omega]&v\\0&0\end{bmatrix}$, where $[\omega]$ is the skew-symmetric $3\times3$
matrix with $[\omega]y=\omega\times y$. A real $4\times4$ matrix $A$ lies in $\mathfrak{se}(3)$
if and only if $A=\begin{bmatrix}[\omega]&v\\0&0\end{bmatrix}$ for some $\omega,v\in\mathbb R^3$.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press, 2017, §3.3.2, (3.71). -/
lemma mem_se3_iff (A : Mat₄) : A ∈ se3 ↔
    ∃ ω v : Vec₃, A = fromBlocks (crossProductMatrix ω) (replicateCol Unit v) 0 0 := by
  change (∃ V, twistHat V = A) ↔ _
  constructor
  · rintro ⟨V, rfl⟩
    exact ⟨V ∘ Sum.inl, V ∘ Sum.inr, rfl⟩
  · rintro ⟨ω, v, rfl⟩
    exact ⟨Sum.elim ω v, rfl⟩

/-- Read angular coordinates from the leading square and linear coordinates from the last column. -/
private def velocityCoords (A : Mat₄) : Twist :=
  Sum.elim (crossProductVee A.toBlocks₁₁) (fun i => A (Sum.inl i) (Sum.inr ()))

private lemma velocityCoords_hat (V : Twist) : velocityCoords (twistHat V) = V := by
  change Sum.elim (crossProductVee (fromBlocks (crossProductMatrix (V ∘ Sum.inl))
    (replicateCol Unit (V ∘ Sum.inr)) (0 : Matrix Unit (Fin 3) ℝ)
    (0 : Matrix Unit Unit ℝ)).toBlocks₁₁) (V ∘ Sum.inr) = V
  simp

/-- The real-linear bijection from angular-first twists to `se3`. Its inverse is the vee map.
Source: Lynch and Park, *Modern Robotics*, §3.3.2, (3.69)–(3.71). -/
def twistHatEquiv : Twist ≃ₗ[ℝ] se3 where
  toFun V := ⟨twistHat V, ⟨V, rfl⟩⟩
  invFun A := Sum.elim (crossProductVee A.val.toBlocks₁₁)
    (fun i => A.val (Sum.inl i) (Sum.inr ()))
  left_inv := by exact velocityCoords_hat
  right_inv A := by
    apply Subtype.ext
    obtain ⟨V, hV⟩ := A.property
    change twistHat (velocityCoords A.val) = A.val
    rw [← hV, velocityCoords_hat]
  map_add' V W := Subtype.ext (twistHat.map_add V W)
  map_smul' c V := Subtype.ext (twistHat.map_smul c V)

/-- The vee map is the inverse linear bijection from `se3` to angular-first twists. -/
def twistVee : se3 ≃ₗ[ℝ] Twist := twistHatEquiv.symm

/-- **The dimension of se(3).** The real vector space $\mathfrak{se}(3)$ of the real $4\times4$
matrices $\begin{bmatrix}[\omega]&v\\0&0\end{bmatrix}$ with $\omega,v\in\mathbb R^3$, where
$[\omega]$ is the skew-symmetric $3\times3$ matrix with $[\omega]y=\omega\times y$, has
dimension $6$.

Source: R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic
Manipulation*, CRC Press, 1994, Appendix A, §3.1, p. 417. -/
lemma finrank_se3 : Module.finrank ℝ se3 = 6 := by
  rw [← twistHatEquiv.finrank_eq]
  simp [Twist]

/-- The adjoint-algebra matrix of `(ω, v)`, with blocks `[[[ω], 0], [[v], [ω]]]`.
Source: Lynch and Park, *Modern Robotics*, §8.2.2, Definition 8.3, (8.37)–(8.38). -/
def adMatrix (V : Twist) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fromBlocks (crossProductMatrix (V ∘ Sum.inl)) 0
    (crossProductMatrix (V ∘ Sum.inr)) (crossProductMatrix (V ∘ Sum.inl))

/-- **The adjoint matrix gives the twist bracket.** For twists $\mathcal V_1=(\omega_1,v_1)$ and
$\mathcal V_2=(\omega_2,v_2)$ with $\omega_1,v_1,\omega_2,v_2\in\mathbb R^3$, let
$[\mathrm{ad}_{\mathcal V_1}]=\begin{bmatrix}[\omega_1]&0\\ {[v_1]}&[\omega_1]\end{bmatrix}$ be
the real $6\times6$ block matrix, where $[x]$ is the skew-symmetric $3\times3$ matrix with
$[x]y=x\times y$. Then $[\mathrm{ad}_{\mathcal V_1}]\mathcal V_2$ is the twist
$(\omega_1\times\omega_2,\ \omega_1\times v_2+v_1\times\omega_2)$.

Source: Lynch and Park, *Modern Robotics*, §8.2.2, Definition 8.3, (8.37), and the
vector calculation on p. 289. -/
lemma adMatrix_mulVec (V W : Twist) : adMatrix V *ᵥ W = twistBracket V W := by
  simp [adMatrix, twistBracket, fromBlocks_mulVec, add_comm]

/-! ## B. Space and body velocities -/

private lemma homogeneousMatrix_eq_blocks (R : Mat₃) (p : Vec₃) :
    homogeneousMatrix R p = fromBlocks R (replicateCol Unit p) 0 1 := rfl

private lemma homogeneousMatrix_inv (R : Rot₃) (p : Vec₃) :
    (homogeneousMatrix R.val p)⁻¹ = homogeneousMatrix R.valᵀ (-(R.valᵀ *ᵥ p)) := by
  apply Matrix.inv_eq_left_inv
  have h := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).1
  symm at h
  have ht : R.valᵀ * R.val = 1 := mul_eq_one_comm.mp h.symm
  simp [homogeneousMatrix_eq_blocks, fromBlocks_multiply, ← replicateCol_mulVec,
    ← replicateCol_add, ht, fromBlocks_one]

private lemma hasDerivAt_homogeneousMatrix {R : ℝ → Mat₃} {p : ℝ → Vec₃} {D : Mat₃}
    {v : Vec₃} {t : ℝ} (hR : HasDerivAt R D t) (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => homogeneousMatrix (R s) (p s)) (velocityMatrix D v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  rcases i with i | i <;> rcases j with j | j
  · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hR i) j
  · exact hasDerivAt_pi.mp hp i
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t ((1 : Matrix Unit Unit ℝ) i j)

/-- The angular coordinates of the space twist are `crossProductVee (R' * Rᵀ)`, and its spatial
linear coordinate is `p' - (R' * Rᵀ) *ᵥ p`. Under the rotation-curve hypotheses of
`spaceTwist_spec`, the angular block of its hat is `R' * Rᵀ`.
Source: Lynch and Park, *Modern Robotics*, §3.3.2, (3.72). -/
noncomputable def spaceTwist (R : ℝ → Mat₃) (p : ℝ → Vec₃) (t : ℝ) : Twist :=
  let Ω := deriv R t * (R t)ᵀ
  Sum.elim (crossProductVee Ω) (deriv p t - Ω *ᵥ p t)

/-- The angular coordinates of the body twist are `crossProductVee (Rᵀ * R')`, and its linear
coordinate is `Rᵀ *ᵥ p'`. Under the rotation-curve hypotheses of `bodyTwist_spec`, the angular
block of its hat is `Rᵀ * R'`.
Source: Lynch and Park, *Modern Robotics*, §3.3.2, (3.69)–(3.71). -/
noncomputable def bodyTwist (R : ℝ → Mat₃) (p : ℝ → Vec₃) (t : ℝ) : Twist :=
  Sum.elim (crossProductVee ((R t)ᵀ * deriv R t)) ((R t)ᵀ *ᵥ deriv p t)

section RigidBodyBridge

open Time

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

/-- The ambient real-time matrix curve of a rigid body's orientation. -/
private noncomputable def rigidBodyOrientationCurve (M : RigidBodyMotion 3) : ℝ → Mat₃ :=
  fun τ => (M.orientation (toRealCLE.symm τ)).1

private lemma deriv_rigidBodyOrientation (M : RigidBodyMotion 3) (t : Time)
    (hR : DifferentiableAt ℝ (rigidBodyOrientationCurve M) (toRealCLE t)) :
    ∂ₜ (fun s => (M.orientation s).1) t = deriv (rigidBodyOrientationCurve M) (toRealCLE t) := by
  have hfun : (fun s => (M.orientation s).1) =
      fun s => rigidBodyOrientationCurve M (toRealCLE s) := by
    funext s
    simp [rigidBodyOrientationCurve]
  rw [hfun]
  exact Time.deriv_comp_toRealCLE_of_hasDerivAt _ t _ hR.hasDerivAt

private lemma rigidBodyOrientationCurve_at_time (M : RigidBodyMotion 3) (t : Time) :
    rigidBodyOrientationCurve M (toRealCLE t) = (M.orientation t).1 := by
  simp [rigidBodyOrientationCurve]

/-- **The angular part of the space twist.** Let a rigid body move in $\mathbb R^3$ with
orientation $R(t)\in\mathrm{SO}(3)$ at time $t$, let $p$ be a curve in $\mathbb R^3$, and let
the space twist of $(R,p)$ at $t$ be $\bigl(\Omega^\vee,\ \dot p-\Omega p\bigr)$ with
$\Omega=\dot RR^\top$, all evaluated at $t$, where $A^\vee=(A_{32},A_{13},A_{21})$ for a
$3\times3$ matrix $A$. At every time $t_0$ at which $R$ is differentiable, the first three
coordinates of the space twist are the body's spatial angular velocity
$\bigl(\dot R(t_0)R(t_0)^\top\bigr)^\vee$.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press, 2017, §3.2.2, (3.37), and §3.3.2, (3.74). -/
lemma spaceTwist_inl_eq_angularVelocity (M : RigidBodyMotion 3) (p : ℝ → Vec₃) (t : Time)
    (hR : DifferentiableAt ℝ (fun τ => (M.orientation (toRealCLE.symm τ)).1) (toRealCLE t)) :
    spaceTwist (fun τ => (M.orientation (toRealCLE.symm τ)).1) p (toRealCLE t) ∘ Sum.inl =
      M.angularVelocity t := by
  change spaceTwist (rigidBodyOrientationCurve M) p (toRealCLE t) ∘ Sum.inl = _
  have hd := deriv_rigidBodyOrientation M t hR
  funext i
  simp only [Function.comp_apply, spaceTwist, Sum.elim_inl, RigidBodyMotion.angularVelocity_eq,
    RigidBodyMotion.angularVelocityTensor_eq, hd, rigidBodyOrientationCurve_at_time]

/-- **The angular part of the body twist.** Let a rigid body move in $\mathbb R^3$ with
orientation $R(t)\in\mathrm{SO}(3)$ at time $t$, let $p$ be a curve in $\mathbb R^3$, and let
the body twist of $(R,p)$ at $t$ be $\bigl(\Omega^\vee,\ R^\top\dot p\bigr)$ with
$\Omega=R^\top\dot R$, all evaluated at $t$, where $A^\vee=(A_{32},A_{13},A_{21})$ for a
$3\times3$ matrix $A$. At every time $t_0$ at which $R$ is differentiable, the first three
coordinates of the body twist are the body's angular velocity in body coordinates,
$\bigl(R(t_0)^\top\dot R(t_0)\bigr)^\vee$.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press, 2017, §3.2.2, (3.38), and §3.3.2, (3.70)–(3.71). -/
lemma bodyTwist_inl_eq_bodyAngularVelocity (M : RigidBodyMotion 3) (p : ℝ → Vec₃) (t : Time)
    (hR : DifferentiableAt ℝ (fun τ => (M.orientation (toRealCLE.symm τ)).1) (toRealCLE t)) :
    bodyTwist (fun τ => (M.orientation (toRealCLE.symm τ)).1) p (toRealCLE t) ∘ Sum.inl =
      M.bodyAngularVelocity t := by
  change bodyTwist (rigidBodyOrientationCurve M) p (toRealCLE t) ∘ Sum.inl = _
  have hd := deriv_rigidBodyOrientation M t hR
  funext i
  simp only [Function.comp_apply, bodyTwist, Sum.elim_inl, RigidBodyMotion.bodyAngularVelocity_eq,
    RigidBodyMotion.bodyAngularVelocityTensor_eq, hd, rigidBodyOrientationCurve_at_time]

end RigidBodyBridge

section Curves

variable {U : Set ℝ} {R : ℝ → Mat₃} {p : ℝ → Vec₃} {t : ℝ}

private lemma curve_skew (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U)
    (hSO : ∀ s ∈ U, R s ∈ Rot₃) (ht : t ∈ U) :
    (deriv R t * (R t)ᵀ)ᵀ = -(deriv R t * (R t)ᵀ) ∧
      ((R t)ᵀ * deriv R t)ᵀ = -((R t)ᵀ * deriv R t) := by
  have hso := MathlibExt.Physics.so3_crossProduct
  dsimp only at hso
  obtain ⟨hs, hb⟩ := hso.2.2.2.2.2.2.2.2 U R hU hR hSO t ht
  exact ⟨(LieAlgebra.Orthogonal.mem_so _ _ _).mp hs,
    (LieAlgebra.Orthogonal.mem_so _ _ _).mp hb⟩

private lemma deriv_motion (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U)
    (hp : ContDiffOn ℝ 1 p U) (ht : t ∈ U) :
    deriv (fun s => homogeneousMatrix (R s) (p s)) t = velocityMatrix (deriv R t) (deriv p t) :=
  (hasDerivAt_homogeneousMatrix
    (hR.differentiableOn_one.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    (hp.differentiableOn_one.differentiableAt (hU.mem_nhds ht)).hasDerivAt).deriv

/-- **The space twist of a rigid motion.** Let $U\subseteq\mathbb R$ be open, and let
$R:\mathbb R\to\mathbb R^{3\times3}$ and $p:\mathbb R\to\mathbb R^3$ be continuously
differentiable on $U$ with $R(s)\in\mathrm{SO}(3)$ for all $s\in U$. For $t\in U$ let
$T=\begin{bmatrix}R&p\\0&1\end{bmatrix}$ and $\Omega=\dot RR^\top$, all evaluated at $t$, and
let the space twist be $\mathcal V_s=(\Omega^\vee,\ \dot p-\Omega p)$, where
$A^\vee=(A_{32},A_{13},A_{21})$ for a $3\times3$ matrix $A$. Then its matrix
$[\mathcal V_s]=\begin{bmatrix}[\Omega^\vee]&\dot p-\Omega p\\0&0\end{bmatrix}$ equals
$\begin{bmatrix}\Omega&\dot p-\Omega p\\0&0\end{bmatrix}$ and also $\dot T\,T^{-1}$, where $[x]$
is the skew-symmetric $3\times3$ matrix with $[x]y=x\times y$.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press, 2017, §3.3.2, (3.72) and (3.74). -/
lemma spaceTwist_spec (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U)
    (hp : ContDiffOn ℝ 1 p U) (hSO : ∀ s ∈ U, R s ∈ Rot₃) (ht : t ∈ U) :
    twistHat (spaceTwist R p t) =
      fromBlocks (deriv R t * (R t)ᵀ)
        (replicateCol Unit (deriv p t - (deriv R t * (R t)ᵀ) *ᵥ p t)) 0 0 ∧
    twistHat (spaceTwist R p t) =
      deriv (fun s => homogeneousMatrix (R s) (p s)) t * (homogeneousMatrix (R t) (p t))⁻¹ := by
  have hskew := (curve_skew hU hR hSO ht).1
  have hhat : twistHat (spaceTwist R p t) = velocityMatrix (deriv R t * (R t)ᵀ)
      (deriv p t - (deriv R t * (R t)ᵀ) *ᵥ p t) := by
    change velocityMatrix (crossProductMatrix (crossProductVee _)) _ = _
    rw [crossProductMatrix_crossProductVee hskew]
    rfl
  refine ⟨hhat, ?_⟩
  have hinv := homogeneousMatrix_inv (⟨R t, hSO t ht⟩ : Rot₃) (p t)
  change (homogeneousMatrix (R t) (p t))⁻¹ = _ at hinv
  rw [hhat, deriv_motion hU hR hp ht, hinv]
  simp [velocityMatrix, homogeneousMatrix_eq_blocks, fromBlocks_multiply, ← replicateCol_mulVec,
    ← replicateCol_add, mulVec_neg, mulVec_mulVec, sub_eq_add_neg, add_comm]

/-- **The body twist of a rigid motion.** Let $U\subseteq\mathbb R$ be open, and let
$R:\mathbb R\to\mathbb R^{3\times3}$ and $p:\mathbb R\to\mathbb R^3$ be continuously
differentiable on $U$ with $R(s)\in\mathrm{SO}(3)$ for all $s\in U$. For $t\in U$ let
$T=\begin{bmatrix}R&p\\0&1\end{bmatrix}$ and $\Omega=R^\top\dot R$, all evaluated at $t$, and
let the body twist be $\mathcal V_b=(\Omega^\vee,\ R^\top\dot p)$, where
$A^\vee=(A_{32},A_{13},A_{21})$ for a $3\times3$ matrix $A$. Then its matrix
$[\mathcal V_b]=\begin{bmatrix}[\Omega^\vee]&R^\top\dot p\\0&0\end{bmatrix}$ equals
$\begin{bmatrix}\Omega&R^\top\dot p\\0&0\end{bmatrix}$ and also $T^{-1}\dot T$, where $[x]$ is
the skew-symmetric $3\times3$ matrix with $[x]y=x\times y$.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*,
Cambridge University Press, 2017, §3.3.2, (3.69)–(3.71). -/
lemma bodyTwist_spec (hU : IsOpen U) (hR : ContDiffOn ℝ 1 R U)
    (hp : ContDiffOn ℝ 1 p U) (hSO : ∀ s ∈ U, R s ∈ Rot₃) (ht : t ∈ U) :
    twistHat (bodyTwist R p t) =
      fromBlocks ((R t)ᵀ * deriv R t) (replicateCol Unit ((R t)ᵀ *ᵥ deriv p t)) 0 0 ∧
    twistHat (bodyTwist R p t) =
      (homogeneousMatrix (R t) (p t))⁻¹ * deriv (fun s => homogeneousMatrix (R s) (p s)) t := by
  have hskew := (curve_skew hU hR hSO ht).2
  have hhat : twistHat (bodyTwist R p t) = velocityMatrix ((R t)ᵀ * deriv R t)
      ((R t)ᵀ *ᵥ deriv p t) := by
    change velocityMatrix (crossProductMatrix (crossProductVee _)) _ = _
    rw [crossProductMatrix_crossProductVee hskew]
    rfl
  refine ⟨hhat, ?_⟩
  have hinv := homogeneousMatrix_inv (⟨R t, hSO t ht⟩ : Rot₃) (p t)
  change (homogeneousMatrix (R t) (p t))⁻¹ = _ at hinv
  rw [hhat, deriv_motion hU hR hp ht, hinv]
  simp [velocityMatrix, homogeneousMatrix_eq_blocks, fromBlocks_multiply, ← replicateCol_mulVec]

end Curves

end ClassicalMechanics.RobotKinematics
