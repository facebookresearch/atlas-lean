/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.LinearAlgebra.ExteriorPower.Contraction
import MathlibExt.LinearAlgebra.ExteriorPower.PluckerMap

/-! # Inner and outer decomposition of a Clifford product -/

@[expose] public section
noncomputable section
namespace CliffordAlgebra
namespace GeometricProduct

variable {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

private abbrev Ext (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := ExteriorAlgebra K V
private abbrev Eι := ExteriorAlgebra.ι K (M := V)
private abbrev grade (k : ℕ) : Submodule K (Ext K V) := ⋀[K]^k V
private abbrev proj (k : ℕ) : Ext K V →ₗ[K] Ext K V :=
  GradedAlgebra.proj (grade (K := K) (V := V)) k
private abbrev ctr (a : V) : Ext K V →ₗ[K] Ext K V := contractLeft (Q.associated a)
private abbrev F := equivExterior Q
private abbrev op (x y : Ext K V) := F Q ((F Q).symm x * (F Q).symm y)

private lemma image_scalar (r : K) : F Q (algebraMap K _ r) = algebraMap K _ r :=
  changeForm_algebraMap (changeForm.associated_neg_proof (Q := Q)) r
private lemma image_vec (a : V) : F Q (ι Q a) = Eι a :=
  changeForm_ι (changeForm.associated_neg_proof (Q := Q)) a
private lemma image_left (a : V) (x : CliffordAlgebra Q) :
    F Q (ι Q a * x) = Eι a * F Q x + ctr Q a (F Q x) := by
  simp only [F, equivExterior, changeFormEquiv_apply, changeForm_ι_mul, Eι, ctr,
    map_neg, LinearMap.neg_apply, sub_neg_eq_add]

private lemma inverse_left (a : V) (x : Ext K V) :
    (F Q).symm (Eι a * x) = ι Q a * (F Q).symm x - (F Q).symm (ctr Q a x) := by
  apply (F Q).injective
  rw [map_sub, image_left, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, add_sub_cancel_right]

private lemma op_left (a : V) (x y : Ext K V) : op Q (Eι a * x) y =
    Eι a * op Q x y + ctr Q a (op Q x y) - op Q (ctr Q a x) y := by
  change F Q ((F Q).symm (Eι a * x) * _) = _
  rw [inverse_left, sub_mul, map_sub, mul_assoc, image_left]

omit [Invertible (2 : K)] in
private lemma scalar_ctr {x : Ext K V} (hx : x ∈ grade 0) (d : Module.Dual K V) :
    contractLeft d x = 0 := by
  change x ∈ (ExteriorAlgebra.ι K).range ^ 0 at hx
  rw [pow_zero] at hx
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hx
  exact contractLeft_algebraMap ..

omit [Invertible (2 : K)] in
private lemma grade_vec (a : V) : Eι a ∈ grade (K := K) 1 := by
  change _ ∈ (ExteriorAlgebra.ι K).range ^ 1; rw [pow_one]; exact LinearMap.mem_range_self _ _

omit [Invertible (2 : K)] in
private lemma grade_mul {r s : ℕ} {x y : Ext K V} (hx : x ∈ grade r) (hy : y ∈ grade s) :
    x * y ∈ grade (r + s) := SetLike.mul_mem_graded hx hy

omit [Invertible (2 : K)] in
private lemma grade_ctr {r : ℕ} {x : Ext K V} (hx : x ∈ grade r) (d : Module.Dual K V) :
    contractLeft d x ∈ grade (r - 1) := by
  cases r with
  | zero => rw [scalar_ctr hx]; exact Submodule.zero_mem _
  | succ r => exact ExteriorAlgebra.contractLeft_mem_exteriorPower K V d r x hx

-- The terms strictly below degree n. In particular this is zero for n = 0.
private def lower (n : ℕ) : Submodule K (Ext K V) := ⨆ j : Fin n, grade j.val

omit [Invertible (2 : K)] in
private lemma to_lower {r n : ℕ} {x : Ext K V} (hx : x ∈ grade r) (h : r < n) : x ∈ lower n :=
  Submodule.mem_iSup_of_mem (⟨r, h⟩ : Fin n) hx

omit [Invertible (2 : K)] in
private lemma lower_mono {n m : ℕ} (h : n ≤ m) : lower (K := K) (V := V) n ≤ lower m :=
  iSup_le fun i => fun _ hx => to_lower hx (lt_of_lt_of_le i.isLt h)

private lemma left_lower (a : V) {n : ℕ} {x : Ext K V} (hx : x ∈ lower n) :
    Eι a * x + ctr Q a x ∈ lower (n + 1) := by
  refine Submodule.iSup_induction _ hx
    (motive := fun x => Eι a * x + ctr Q a x ∈ lower (n + 1)) ?_ ?_ ?_
  · intro i x hx
    apply Submodule.add_mem
    · exact to_lower (grade_mul (grade_vec a) hx) (by have := i.isLt; omega)
    · exact to_lower (grade_ctr hx _) (by have := i.isLt; omega)
  · simp
  · intro x y hx hy
    rw [mul_add, map_add, add_add_add_comm]; exact Submodule.add_mem _ hx hy

omit [Invertible (2 : K)] in
private lemma proj_lower {r n : ℕ} {x : Ext K V} (hx : x ∈ lower r) (hn : r ≤ n) :
    proj n x = 0 := by
  refine Submodule.iSup_induction _ hx (motive := fun x => proj n x = 0) ?_ (map_zero _) ?_
  · intro j x hx; exact DirectSum.decompose_of_mem_ne _ hx (by have := j.isLt; omega)
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]

-- Clifford multiplication, in exterior coordinates, has the ordinary exterior product as
-- its highest-degree term. Each contraction in a word loses two degrees relative to wedging.
private lemma top_error (r : ℕ) : ∀ (s : ℕ) (x y : Ext K V), x ∈ grade r → y ∈ grade s →
    op Q x y - x * y ∈ lower (r + s) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro s x y hx hy
    cases r with
    | zero =>
      change x ∈ (ExteriorAlgebra.ι K).range ^ 0 at hx
      rw [pow_zero] at hx
      obtain ⟨t, rfl⟩ := Submodule.mem_one.mp hx
      have hs : (F Q).symm (algebraMap K _ t) = algebraMap K _ t :=
        (F Q).symm_apply_eq.mpr (image_scalar Q t).symm
      simp only [op, hs, ← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply, sub_self,
        Submodule.zero_mem]
    | succ r =>
      change x ∈ (ExteriorAlgebra.ι K).range ^ (r + 1) at hx
      rw [pow_succ'] at hx
      induction hx using Submodule.mul_induction_on' with
      | add x₁ x₂ _ _ h₁ h₂ =>
        simpa only [op, map_add, add_mul, add_sub_add_comm] using
          (Submodule.add_mem (lower (r + 1 + s)) h₁ h₂)
      | mem_mul_mem z hz x hx =>
        obtain ⟨a, rfl⟩ := hz
        have her := ih r (by omega) s x y hx hy
        have he := left_lower Q a her
        have hw := grade_mul hx hy
        have hc := grade_ctr hw (Q.associated a)
        have hterm : op Q (ctr Q a x) y ∈ lower (r + 1 + s) := by
          cases r with
          | zero =>
            rw [show ctr Q a x = 0 from scalar_ctr hx _]; simp [op]
          | succ k =>
            have hp := grade_ctr hx (Q.associated a)
            have hh := ih k (by omega) s (ctr Q a x) y hp hy
            have hbase := to_lower (grade_mul hp hy) (n := k + 1 + 1 + s) (by omega)
            have := (lower_mono (K := K) (V := V) (show k + s ≤ k + 1 + 1 + s by omega)) hh
            convert (lower (k + 1 + 1 + s)).add_mem this hbase using 1; abel
        have he' : Eι a * (op Q x y - x * y) + ctr Q a (op Q x y - x * y) ∈ lower (r + 1 + s) := by
          simpa only [show r + s + 1 = r + 1 + s by omega] using he
        have h := (lower (r + 1 + s)).sub_mem ((lower (r + 1 + s)).add_mem he'
          (to_lower hc (by omega))) hterm
        rw [op_left, mul_assoc]; convert h using 1; simp only [mul_sub, map_sub]; abel

private lemma image_contract (d : Module.Dual K V) (x : CliffordAlgebra Q) :
    F Q (contractLeft d x) = contractLeft d (F Q x) :=
  changeForm_contractLeft (changeForm.associated_neg_proof (Q := Q)) d x

omit [Invertible (2 : K)] in
private lemma involute_contract {P : QuadraticForm K V} (d : Module.Dual K V)
    (x : CliffordAlgebra P) :
    involute (contractLeft d x) = -contractLeft d (involute x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [contractLeft_algebraMap, map_zero, AlgHom.commutes, neg_zero]
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | ι_mul x a hx =>
    simp only [contractLeft_ι_mul, map_sub, map_smul, map_mul, involute_ι, hx, neg_mul,
      map_neg, neg_neg, mul_neg]

private lemma image_involute (x : CliffordAlgebra Q) : F Q (involute x) = involute (F Q x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes, image_scalar]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x a hx =>
    simp only [map_mul, involute_ι, neg_mul, map_neg, image_left, hx, map_add, Eι,
      ExteriorAlgebra.ι, ctr, involute_contract]; abel

omit [Invertible (2 : K)] in
private lemma grade_sign {r : ℕ} {x : Ext K V} (hx : x ∈ grade r) :
    involute x = (-1 : K) ^ r • x := by
  change x ∈ (ExteriorAlgebra.ι K).range ^ r at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap t => simp only [AlgHom.commutes, pow_zero, one_smul]
  | add x y i _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | mem_mul v hv i x _ ih =>
    obtain ⟨v, rfl⟩ := hv
    rw [map_mul, involute_ι, ih, neg_mul, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

private lemma twice_polar (a b : V) : QuadraticMap.polar Q a b = 2 * Q.associated a b := by
  have h := congrArg (fun f : LinearMap.BilinForm K V => f a b) (Q.two_nsmul_associated K)
  simpa only [two_smul, LinearMap.add_apply, two_mul, QuadraticMap.polarBilin_apply_apply]
    using h.symm

-- The twisted commutator realizes twice the contraction on the entire Clifford algebra.
private lemma twisted_commutator (a : V) (x : CliffordAlgebra Q) :
    ι Q a * x - involute x * ι Q a = (2 : K) • contractLeft (Q.associated a) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [AlgHom.commutes, Algebra.commutes, contractLeft_algebraMap, smul_zero, sub_self]
  | add x y hx hy =>
    rw [map_add, mul_add, add_mul, add_sub_add_comm, hx, hy, map_add, smul_add]
  | ι_mul x v hx =>
    rw [map_mul, involute_ι, neg_mul, neg_mul, sub_neg_eq_add, contractLeft_ι_mul]
    calc
      _ = (ι Q a * ι Q v + ι Q v * ι Q a) * x - ι Q v * (ι Q a * x - involute x * ι Q a) := by
        simp only [add_mul, mul_sub, mul_assoc]; abel
      _ = _ := by
        rw [ι_mul_ι_add_swap, twice_polar, ← Algebra.smul_def, hx, smul_sub,
          smul_smul, mul_smul_comm]

private abbrev wedge (x y : CliffordAlgebra Q) := (F Q).symm (F Q x * F Q y)
private abbrev innerPart (a : V) (x : CliffordAlgebra Q) := (F Q).symm (ctr Q a (F Q x))
private abbrev component (k : ℕ) (x : CliffordAlgebra Q) := (F Q).symm (proj k (F Q x))

private lemma homogeneous_parts (r : ℕ) (a : V) (x : CliffordAlgebra Q) (hx : F Q x ∈ grade r) :
    ι Q a * x = innerPart Q a x + wedge Q (ι Q a) x ∧
    component Q (r - 1) (ι Q a * x) = innerPart Q a x ∧
    component Q (r + 1) (ι Q a * x) = wedge Q (ι Q a) x ∧
    innerPart Q a x = (2 : K)⁻¹ • (ι Q a * x - (-1 : K) ^ r • (x * ι Q a)) ∧
    wedge Q (ι Q a) x = (2 : K)⁻¹ • (ι Q a * x + (-1 : K) ^ r • (x * ι Q a)) ∧
    (r = 0 → innerPart Q a x = 0) ∧ ∀ k, k ≠ r - 1 → k ≠ r + 1 → component Q k (ι Q a * x) = 0 := by
  have hsign : involute x = (-1 : K) ^ r • x := (F Q).injective (by
    rw [image_involute, map_smul]; exact grade_sign hx)
  have hcut : innerPart Q a x = contractLeft (Q.associated a) x :=
    (F Q).symm_apply_eq.mpr (image_contract Q _ x).symm
  have hsub := twisted_commutator Q a x
  rw [hsign, smul_mul_assoc, ← hcut] at hsub
  have hsplit : ι Q a * x = innerPart Q a x + wedge Q (ι Q a) x := by
    apply (F Q).injective
    simp only [map_add, innerPart, wedge, LinearEquiv.apply_symm_apply, image_left, image_vec]; abel
  have hadd : ι Q a * x + (-1 : K) ^ r • (x * ι Q a) = (2 : K) • wedge Q (ι Q a) x := by
    calc
      _ = (ι Q a * x + ι Q a * x) - (ι Q a * x - (-1 : K) ^ r • (x * ι Q a)) := by abel
      _ = _ := by rw [hsub, hsplit, two_smul, two_smul]; abel
  have hu : Eι a * F Q x ∈ grade (r + 1) := by
    simpa only [Nat.add_comm 1 r] using grade_mul (grade_vec a) hx
  have hd : ctr Q a (F Q x) ∈ grade (r - 1) := grade_ctr hx (Q.associated a)
  have hne : r - 1 ≠ r + 1 := by omega
  refine ⟨hsplit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (F Q).symm.injective.eq_iff.mpr
    rw [image_left, map_add]
    rw [show proj (r - 1) (Eι a * F Q x) = 0 from DirectSum.decompose_of_mem_ne _ hu hne.symm,
      zero_add]
    exact DirectSum.decompose_of_mem_same _ hd
  · unfold component wedge; rw [image_vec, image_left, map_add]
    change (F Q).symm (_ + _) = _
    rw [show proj (r + 1) _ = Eι a * F Q x from DirectSum.decompose_of_mem_same _ hu,
      show proj (r + 1) (ctr Q a (F Q x)) = 0 from DirectSum.decompose_of_mem_ne _ hd hne, add_zero]
  · rw [hsub, inv_smul_smul₀ (Invertible.ne_zero (2 : K))]
  · rw [hadd, inv_smul_smul₀ (Invertible.ne_zero (2 : K))]
  · rintro rfl; unfold innerPart; rw [show ctr Q a (F Q x) = 0 from scalar_ctr hx _, map_zero]
  · intro k hkd hku
    unfold component; rw [image_left, map_add,
      show proj k _ = 0 from DirectSum.decompose_of_mem_ne _ hu hku.symm,
      show proj k _ = 0 from DirectSum.decompose_of_mem_ne _ hd hkd.symm, add_zero, map_zero]

omit [Invertible (2 : K)] in
private lemma pair_wedge_zero (a b : V) :
    Eι (K := K) a * Eι b = 0 ↔ ¬LinearIndependent K ![a, b] := by
  have he : (exteriorPower.ιMulti K 2 ![a, b] : Ext K V) = Eι a * Eι b := by
    rw [exteriorPower.ιMulti_apply_coe]; simp [ExteriorAlgebra.ιMulti_succ_apply]
  constructor
  · intro hz hi; apply exteriorPower.ιMulti_ne_zero_of_linearIndependent hi
    exact Subtype.ext (he.trans hz)
  · intro h
    exact he.symm.trans (congrArg Subtype.val ((exteriorPower.ιMulti K 2).map_linearDependent _ h))

/-- **Inner and outer parts of the geometric product.**
Let $K$ be a field of characteristic different from two and $Q$ a quadratic form on a
$K$-vector space $V$, not necessarily finite dimensional. Use the Clifford convention
$a^2=Q(a)$ for embedded vectors. Write $B(a,b)=(Q(a+b)-Q(a)-Q(b))/2$ and let $\Phi$ be the
canonical linear isomorphism from the Clifford algebra to the exterior algebra. Define the
grade projections $P_k$, outer product $\wedge$ and vector contraction $a\lrcorner X$ by
transporting the exterior grade projections, multiplication, and contraction by $B(a,\cdot)$
through $\Phi$. In particular, $X$ has grade $r$ when $\Phi(X)\in\Lambda^r V$.

For homogeneous $X,Y$ of grades $r,s$, one has $P_{r+s}(XY)=X\wedge Y$. For vectors $a,b$,
their product is $ab=B(a,b)+a\wedge b$: the scalar part is $(ab+ba)/2$ and the grade-two
part is $(ab-ba)/2$. The vectors commute exactly when they are linearly dependent, equivalently
when their wedge vanishes; they anticommute exactly when they are $Q$-orthogonal.

For a vector $a$ and a homogeneous $X$ of grade $r$, one has $aX=a\lrcorner X+a\wedge X$
with no components in other grades. The contraction is $(aX-(-1)^r Xa)/2$ in grade $r-1$
(zero for $r=0$); the outer product is $(aX+(-1)^r Xa)/2$ in grade $r+1$.

Source: D. Hestenes, H. Li and A. Rockwood, *New Algebraic Tools for Classical Geometry*,
§1.2, (1.4)–(1.13), (1.26) and (1.29), pp. 3–6 of the
[authors’ copy](https://davidhestenes.net/geocalc/pdf/CompGeom-ch1.pdf), for finite-dimensional
real geometric algebra. The field-general formulas with no dimension bound, their identification
with transported exterior multiplication and contraction, and the two equivalences for vectors
are derived here. -/
theorem inner_outer_decomposition {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    let Φ := equivExterior Q
    let P := fun k x => Φ.symm (GradedAlgebra.proj (fun n => ⋀[K]^n V) k (Φ x))
    let wedge := fun x y => Φ.symm (Φ x * Φ y)
    let contraction := fun a x => Φ.symm (contractLeft (Q.associated a) (Φ x))
    (∀ a b, Q.associated a b = (2 : K)⁻¹ * (Q (a + b) - Q a - Q b)) ∧
    (∀ r s x y, Φ x ∈ ⋀[K]^r V → Φ y ∈ ⋀[K]^s V → P (r + s) (x * y) = wedge x y) ∧
    (∀ a b : V, let X := ι Q a; let Y := ι Q b
      X * Y = algebraMap K _ (Q.associated a b) + wedge X Y ∧
      P 0 (X * Y) = algebraMap K _ (Q.associated a b) ∧
      P 0 (X * Y) = (2 : K)⁻¹ • (X * Y + Y * X) ∧
      P 2 (X * Y) = (2 : K)⁻¹ • (X * Y - Y * X) ∧
      (X * Y = Y * X ↔ ¬LinearIndependent K ![a, b]) ∧
      (wedge X Y = 0 ↔ ¬LinearIndependent K ![a, b]) ∧
      (X * Y = -(Y * X) ↔ Q.IsOrtho a b)) ∧
    (∀ r (a : V) x, Φ x ∈ ⋀[K]^r V → let A := ι Q a
      A * x = contraction a x + wedge A x ∧ P (r - 1) (A * x) = contraction a x ∧
      P (r + 1) (A * x) = wedge A x ∧
      contraction a x = (2 : K)⁻¹ • (A * x - (-1 : K) ^ r • (x * A)) ∧
      wedge A x = (2 : K)⁻¹ • (A * x + (-1 : K) ^ r • (x * A)) ∧
      (r = 0 → contraction a x = 0) ∧ ∀ k, k ≠ r - 1 → k ≠ r + 1 → P k (A * x) = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, homogeneous_parts Q⟩
  · intro a b
    change _ = (2 : K)⁻¹ * QuadraticMap.polar Q a b
    rw [twice_polar, ← mul_assoc, inv_mul_cancel₀ (Invertible.ne_zero (2 : K)), one_mul]
  · intro r s x y hx hy; apply congrArg (F Q).symm
    have h := proj_lower (top_error Q r s _ _ hx hy) (le_refl (r + s))
    rw [map_sub, sub_eq_zero] at h
    have hm : proj (r + s) (F Q x * F Q y) = _ :=
      DirectSum.decompose_of_mem_same _ (grade_mul hx hy)
    simpa only [op, LinearEquiv.symm_apply_apply] using h.trans hm
  · intro a b
    have hy : F Q (ι Q b) ∈ grade 1 := image_vec Q b ▸ grade_vec b
    obtain ⟨h, h0, h2, hD, hW, -, -⟩ := homogeneous_parts Q 1 a (ι Q b) hy
    simp only [pow_one, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg] at hD hW
    have hd : innerPart Q a (ι Q b) = algebraMap K _ (Q.associated a b) := by
      apply (F Q).symm_apply_eq.mpr; rw [image_scalar, image_vec]; exact contractLeft_ι ..
    have hw : wedge Q (ι Q a) (ι Q b) = 0 ↔ ¬LinearIndependent K ![a, b] := by
      rw [wedge, image_vec, image_vec, map_eq_zero_iff _ (F Q).symm.injective]
      exact pair_wedge_zero a b
    refine ⟨hd ▸ h, h0.trans hd, h0.trans hD, h2.trans hW, ?_, hw, ?_⟩
    · rw [← hw, hW, smul_eq_zero, or_iff_right (inv_ne_zero (Invertible.ne_zero (2 : K))),
        sub_eq_zero]
    · rw [← add_eq_zero_iff_eq_neg, ι_mul_ι_add_swap, map_eq_zero_iff _ (algebraMap K _).injective,
        twice_polar, mul_eq_zero, or_iff_right (Invertible.ne_zero (2 : K)),
        QuadraticMap.associated_isOrtho]

end GeometricProduct
end CliffordAlgebra
