/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.Defs
public import MathlibExt.Geometry.OptimalMoebius.OddMapZero
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Two perpendicular coplanar bends

Let $P_c$ be a continuous family of rulings of a paper Moebius band, with $P_c$ the segment from
$(0, c - s(c)/2)$ to $(1, c + s(c)/2)$, $s$ continuous and $s(c + a) = -s(c)$, so that
$P_{c+a}$ is the image of $P_c$ under the glide reflection. Orient each bend from its end on
$x = 0$ to its end on $x = 1$ and let $e(c)$ be its unit direction and $m(c) = f(1/2, c)$ its
midpoint; then $e(c + a) = -e(c)$ and $m(c + a) = m(c)$. The map
$$F(c, d) = (\langle e(c), e(c') \rangle, \det(m(c) - m(c'), e(c), e(c'))), \quad c' = c + d a,$$
satisfies $F(c, 0) = (1, 0)$, $F(c, 1) = (-1, 0)$ and $F(c + d a, 1 - d) = -F(c, d)$, so
`exists_zero_of_odd_on_band` gives a zero with $0 < d < 1$, that is, two bends with perpendicular
directions spanning a plane that contains both midpoints, so their lines meet. The bend
$P_{c'}$ lies between $P_c$ and its glide image, as the endpoints are monotone.

This is the T-lemma of R. E. Schwartz, *The optimal paper Moebius band*,
Ann. of Math. 201 (2025), Section 2.

## Main results

* `exists_perpendicular_meeting_rulings`: the two rulings `T` and `B`.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open Set RealInnerProductSpace
open MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The bend vector $f(1, c + s(c)/2) - f(0, c - s(c)/2)$ of the ruling with midpoint $c$. -/
private noncomputable def bendVec (f : ℝ² → ℝ³) (s : ℝ → ℝ) (c : ℝ) : ℝ³ :=
  f !₂[1, c + s c / 2] - f !₂[0, c - s c / 2]

/-- The unit direction of the bend with midpoint $c$. -/
private noncomputable def bendDir (f : ℝ² → ℝ³) (s : ℝ → ℝ) (c : ℝ) : ℝ³ :=
  ‖bendVec f s c‖⁻¹ • bendVec f s c

/-- The image $f(1/2, c)$ of the centerline point at height $c$. -/
private noncomputable def bendMid (f : ℝ² → ℝ³) (c : ℝ) : ℝ³ :=
  f !₂[1 / 2, c]

/-- The triple product $\det(u, v, w)$ of three vectors of $\mathbb{R}^3$. -/
private noncomputable def triple (u v w : ℝ³) : ℝ :=
  (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]).det

/-- The map $F(c, d) = (\langle e(c), e(c') \rangle, \det(m(c) - m(c'), e(c), e(c')))$ with
$c' = c + d a$. -/
private noncomputable def bendPairMap (f : ℝ² → ℝ³) (s : ℝ → ℝ) (a : ℝ) (p : ℝ × ℝ) : ℝ² :=
  !₂[⟪bendDir f s p.1, bendDir f s (p.1 + p.2 * a)⟫,
    triple (bendMid f p.1 - bendMid f (p.1 + p.2 * a)) (bendDir f s p.1)
      (bendDir f s (p.1 + p.2 * a))]

private theorem triple_zero_left (v w : ℝ³) : triple 0 v w = 0 := by
  simp [triple, Matrix.det_fin_three, Matrix.of_apply]

private theorem triple_neg_swap (u v w : ℝ³) : triple (-u) w (-v) = -triple u v w := by
  simp only [triple, Matrix.det_fin_three, WithLp.ofLp_neg, Matrix.of_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.neg_apply,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem continuous_triple {X : Type*} [TopologicalSpace X] {u v w : X → ℝ³}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous fun x => triple (u x) (v x) (w x) := by
  simp only [triple, Matrix.det_fin_three, Matrix.of_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fun_prop

/-- If `w` has zero triple product with two orthonormal vectors, it lies in their span. -/
private theorem exists_eq_of_triple_eq_zero {w e₁ e₂ : ℝ³} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h : triple w e₁ e₂ = 0) : ∃ α β : ℝ, w = α • e₁ + β • e₂ := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hid : v 0 • w + v 1 • e₁ + v 2 • e₂ = 0 := by
    ext i
    have := congrFun hv i
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
    simpa using this
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hv0' : v 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hid
    have i1 := congrArg (fun x => ⟪e₁, x⟫) hid
    have i2 := congrArg (fun x => ⟪e₂, x⟫) hid
    simp only [inner_add_right, inner_smul_right, h11, h12, h21, h22, inner_zero_right] at i1 i2
    apply hv0
    ext i
    fin_cases i
    · exact h0
    · simpa using i1
    · simpa using i2
  refine ⟨-v 1 / v 0, -v 2 / v 0, ?_⟩
  have hw : v 0 • w = -(v 1 • e₁ + v 2 • e₂) := by
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact hid
  calc w = (v 0)⁻¹ • (v 0 • w) := by rw [smul_smul, inv_mul_cancel₀ hv0', one_smul]
    _ = _ := by rw [hw]; module

section Family

variable {f : ℝ² → ℝ³} {s : ℝ → ℝ} {a : ℝ}

private theorem bendVec_add (hfg : ∀ p ∈ unitStrip, f (period a p) = f p)
    (hsa : ∀ c, s (c + a) = -s c) (c : ℝ) : bendVec f s (c + a) = -bendVec f s c := by
  have h0 : f !₂[1, c + a + s (c + a) / 2] = f !₂[0, c - s c / 2] := by
    rw [← hfg !₂[0, c - s c / 2] (by simp [unitStrip]), hsa]
    simp only [period]
    congr 1
    ext i; fin_cases i <;> simp
    ring
  have h1 : f !₂[0, c + a - s (c + a) / 2] = f !₂[1, c + s c / 2] := by
    rw [← hfg !₂[1, c + s c / 2] (by simp [unitStrip]), hsa]
    simp only [period]
    congr 1
    ext i; fin_cases i <;> simp
    ring
  simp only [bendVec, h0, h1, neg_sub]

private theorem bendDir_add (hfg : ∀ p ∈ unitStrip, f (period a p) = f p)
    (hsa : ∀ c, s (c + a) = -s c) (c : ℝ) : bendDir f s (c + a) = -bendDir f s c := by
  simp only [bendDir, bendVec_add hfg hsa, norm_neg, smul_neg]

private theorem bendMid_add (hfg : ∀ p ∈ unitStrip, f (period a p) = f p) (c : ℝ) :
    bendMid f (c + a) = bendMid f c := by
  rw [bendMid, bendMid, ← hfg !₂[1 / 2, c] (by simp [unitStrip]; norm_num)]
  simp only [period]
  congr 1
  ext i; fin_cases i <;> simp
  norm_num

private theorem norm_bendDir (hv : ∀ c, bendVec f s c ≠ 0) (c : ℝ) : ‖bendDir f s c‖ = 1 := by
  simp only [bendDir]
  exact norm_smul_inv_norm (hv c)

private theorem continuous_bendVec (hfc : ContinuousOn f unitStrip) (hs : Continuous s) :
    Continuous (bendVec f s) := by
  have hend : ∀ x ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → ℝ, Continuous g →
      Continuous fun c => f !₂[x, g c] := fun x hx g hg =>
    hfc.comp_continuous (by fun_prop) fun c => by simpa [unitStrip] using hx
  exact (hend 1 (by norm_num) _ (by fun_prop)).sub (hend 0 (by norm_num) _ (by fun_prop))

private theorem continuous_bendDir (hfc : ContinuousOn f unitStrip) (hs : Continuous s)
    (hv : ∀ c, bendVec f s c ≠ 0) : Continuous (bendDir f s) := by
  have h := continuous_bendVec hfc hs
  exact (h.norm.inv₀ fun c => norm_ne_zero_iff.2 (hv c)).smul h

private theorem continuous_bendMid (hfc : ContinuousOn f unitStrip) : Continuous (bendMid f) :=
  hfc.comp_continuous (by fun_prop) fun c => by simp [unitStrip]; norm_num

private theorem continuous_bendPairMap (hfc : ContinuousOn f unitStrip) (hs : Continuous s)
    (hv : ∀ c, bendVec f s c ≠ 0) : Continuous (bendPairMap f s a) := by
  have he := continuous_bendDir hfc hs hv
  have hm := continuous_bendMid hfc
  have h1 : Continuous fun p : ℝ × ℝ => p.1 + p.2 * a := by fun_prop
  have hi : Continuous fun p : ℝ × ℝ => ⟪bendDir f s p.1, bendDir f s (p.1 + p.2 * a)⟫ :=
    (he.comp continuous_fst).inner (he.comp h1)
  have ht : Continuous fun p : ℝ × ℝ => triple (bendMid f p.1 - bendMid f (p.1 + p.2 * a))
      (bendDir f s p.1) (bendDir f s (p.1 + p.2 * a)) :=
    continuous_triple ((hm.comp continuous_fst).sub (hm.comp h1)) (he.comp continuous_fst)
      (he.comp h1)
  unfold bendPairMap
  fun_prop

private theorem bendPairMap_zero (hv : ∀ c, bendVec f s c ≠ 0) (c : ℝ) :
    bendPairMap f s a (c, 0) = !₂[1, 0] := by
  simp only [bendPairMap, zero_mul, add_zero, sub_self, triple_zero_left]
  rw [real_inner_self_eq_norm_sq, norm_bendDir hv]
  norm_num

private theorem bendPairMap_one (hfg : ∀ p ∈ unitStrip, f (period a p) = f p)
    (hsa : ∀ c, s (c + a) = -s c)
    (hv : ∀ c, bendVec f s c ≠ 0) (c : ℝ) : bendPairMap f s a (c, 1) = !₂[-1, 0] := by
  simp only [bendPairMap, one_mul, bendDir_add hfg hsa, bendMid_add hfg, sub_self,
    triple_zero_left, inner_neg_right]
  rw [real_inner_self_eq_norm_sq, norm_bendDir hv]
  norm_num

private theorem bendPairMap_symm (hfg : ∀ p ∈ unitStrip, f (period a p) = f p)
    (hsa : ∀ c, s (c + a) = -s c)
    (c d : ℝ) : bendPairMap f s a (c + d * a, 1 - d) = -bendPairMap f s a (c, d) := by
  have e : c + d * a + (1 - d) * a = c + a := by ring
  simp only [bendPairMap, e, bendDir_add hfg hsa, bendMid_add hfg, inner_neg_right]
  rw [real_inner_comm, ← neg_sub, triple_neg_swap]
  ext i; fin_cases i <;> simp

/-- **The two bends `T` and `B`.** Let $a > 0$ and let $f$ be continuous on the unit strip and
invariant under the glide reflection $(x, y) \mapsto (1 - x, y + a)$. Let $s$ be a $2$-Lipschitz
function with $s(c + a) = -s(c)$ such that for every $c$ the segment from $(0, c - s(c)/2)$ to
$(1, c + s(c)/2)$ is a ruling whose image endpoints differ. Then there are rulings
$T = (y_0, y_1)$ and $B = (z_0, z_1)$ with $y_0 \le z_0 \le y_1 + a$ and
$y_1 \le z_1 \le y_0 + a$ (so $B$ lies weakly between $T$ and its glide image
$(y_1 + a, y_0 + a)$), $B$ different from $T$ and from its glide image, perpendicular image
segments, and image lines that meet. -/
theorem exists_perpendicular_meeting_rulings (ha : 0 < a) (hfc : ContinuousOn f unitStrip)
    (hfg : ∀ p ∈ unitStrip, f (period a p) = f p) (hs : LipschitzWith 2 s)
    (hsa : ∀ c, s (c + a) = -s c) (hR : ∀ c, IsRuling f (c - s c / 2) (c + s c / 2))
    (hv : ∀ c, f !₂[1, c + s c / 2] ≠ f !₂[0, c - s c / 2]) :
    ∃ y₀ y₁ z₀ z₁ : ℝ, IsRuling f y₀ y₁ ∧ IsRuling f z₀ z₁ ∧
      y₀ ≤ z₀ ∧ z₀ ≤ y₁ + a ∧ y₁ ≤ z₁ ∧ z₁ ≤ y₀ + a ∧
      (y₀, y₁) ≠ (z₀, z₁) ∧ (z₀, z₁) ≠ (y₁ + a, y₀ + a) ∧
      ⟪f !₂[1, y₁] - f !₂[0, y₀], f !₂[1, z₁] - f !₂[0, z₀]⟫ = 0 ∧
      ∃ P : ℝ³, P ∈ line[ℝ, f !₂[0, y₀], f !₂[1, y₁]] ∧
        P ∈ line[ℝ, f !₂[0, z₀], f !₂[1, z₁]] := by
  have hv' : ∀ c, bendVec f s c ≠ 0 := fun c => sub_ne_zero.2 (hv c)
  obtain ⟨c, d, ⟨hd0, hd1⟩, hF⟩ := exists_zero_of_odd_on_band (F := bendPairMap f s a)
    (continuous_bendPairMap hfc hs.continuous hv').continuousOn (bendPairMap_zero hv')
    (bendPairMap_one hfg hsa hv') (fun c d _ => bendPairMap_symm hfg hsa c d)
  set c' := c + d * a with hc'
  have hperp := congrArg (· 0) hF
  have htri := congrArg (· 1) hF
  simp only [bendPairMap, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hperp htri
  rw [← hc'] at hperp htri
  -- monotone endpoints
  have hmono : ∀ x y, x ≤ y → x - s x / 2 ≤ y - s y / 2 ∧ x + s x / 2 ≤ y + s y / 2 := by
    intro x y hxy
    have h := hs.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_ofNat] at h
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hdc : c < c' := by rw [hc']; nlinarith
  have hc'a : c' < c + a := by rw [hc']; nlinarith
  obtain ⟨m1, m2⟩ := hmono c c' hdc.le
  obtain ⟨m3, m4⟩ := hmono c' (c + a) hc'a.le
  rw [hsa] at m3 m4
  obtain ⟨α, β, hαβ⟩ :=
    exists_eq_of_triple_eq_zero (norm_bendDir hv' c) (norm_bendDir hv' c') hperp htri
  have hmid : ∀ x, bendMid f x =
      AffineMap.lineMap (f !₂[0, x - s x / 2]) (f !₂[1, x + s x / 2]) (1 / 2 : ℝ) := by
    intro x
    rw [← hR x (1 / 2) ⟨by norm_num, by norm_num⟩, bendMid]
    congr 1
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module]
    ring
  refine ⟨c - s c / 2, c + s c / 2, c' - s c' / 2, c' + s c' / 2, hR c, hR c', m1,
    by linarith, m2, by linarith, ?_, ?_, ?_, bendMid f c - α • bendDir f s c, ?_, ?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    linarith [h.1, h.2]
  · intro h
    simp only [Prod.mk.injEq] at h
    linarith [h.1, h.2]
  · have h := hperp
    simp only [bendDir, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, inv_eq_zero,
      norm_eq_zero, hv', false_or] at h
    exact h
  · rw [show bendMid f c - α • bendDir f s c = AffineMap.lineMap (f !₂[0, c - s c / 2])
        (f !₂[1, c + s c / 2]) (1 / 2 - α * ‖bendVec f s c‖⁻¹) by
      rw [hmid c]
      simp only [bendDir, bendVec, AffineMap.lineMap_apply_module]
      module]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [show bendMid f c - α • bendDir f s c = AffineMap.lineMap (f !₂[0, c' - s c' / 2])
        (f !₂[1, c' + s c' / 2]) (1 / 2 + β * ‖bendVec f s c'‖⁻¹) by
      rw [sub_eq_iff_eq_add.1 hαβ, hmid c']
      simp only [bendDir, bendVec, AffineMap.lineMap_apply_module]
      module]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

end Family

end MathlibExt.Geometry.OptimalMoebius
