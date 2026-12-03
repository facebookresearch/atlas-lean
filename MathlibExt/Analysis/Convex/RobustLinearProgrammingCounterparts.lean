/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Group.PosPart
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality
import Mathlib.Tactic.Linarith

/-!
# Robust counterparts for finite, box and polyhedral uncertainty

For a finite nonempty scenario set, a bound on the maximum is equivalent to a bound in each
scenario. For an affinely perturbed real linear constraint over a nonempty projected polyhedron,
strong LP duality gives a nonnegative certificate; no strict feasibility or boundedness of the
polyhedron is required. For a real box of componentwise nonnegative radii with an unperturbed
right-hand side, the additional worst-case cost is a weighted sum of absolute values.

## References

* Aharon Ben-Tal, Laurent El Ghaoui and Arkadi Nemirovski, *Robust Optimization*, Princeton
  University Press, 2009, §1.3.3, Theorem 1.3.4 and equations (1.3.10), (1.3.12), pp. 20–21
  (the nonnegative-orthant case; see Corollary 1.3.5(i)).
  https://www2.isye.gatech.edu/~nemirovs/FullBookDec11.pdf
-/

open scoped BigOperators Matrix

namespace MathlibExt.Analysis.Convex.RobustLinearProgramming

-- Split each free variable as the difference of two nonnegative variables.
private theorem free_lp_bound_iff {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (c : Fin n → ℝ) (t : ℝ) (hne : ∃ v, 0 ≤ D *ᵥ v + p) :
    (∀ v, 0 ≤ D *ᵥ v + p → c ⬝ᵥ v ≤ t) ↔
      ∃ y, 0 ≤ y ∧ p ⬝ᵥ y ≤ t ∧ Dᵀ *ᵥ y = -c := by
  let A : Matrix (Fin m) (Fin (n + n)) ℝ := fun j => Fin.append (-D j) (D j)
  let e : Fin (n + n) → ℝ := Fin.append c (-c)
  let free (z : Fin (n + n) → ℝ) : Fin n → ℝ := fun i => z (Fin.castAdd n i) - z (Fin.natAdd n i)
  have hfeas (z : Fin (n + n) → ℝ) : A *ᵥ z ≤ p ↔ 0 ≤ D *ᵥ free z + p := by
    have heq : A *ᵥ z = -(D *ᵥ free z) := by
      funext j
      simp only [A, free, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right, Pi.neg_apply, neg_mul, mul_sub, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, neg_sub]
      exact neg_add_eq_sub _ _
    rw [heq]
    exact forall_congr' fun j => by
      simpa only [Pi.neg_apply, Pi.zero_apply, Pi.add_apply, add_comm] using
        (neg_le_iff_add_nonneg (a := (D *ᵥ free z) j) (b := p j))
  have hval (z : Fin (n + n) → ℝ) : e ⬝ᵥ z = c ⬝ᵥ free z := by
    simp only [e, free, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Pi.neg_apply, neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    exact (sub_eq_add_neg _ _).symm
  let lift (v : Fin n → ℝ) : Fin (n + n) → ℝ := Fin.append (fun i => (v i)⁺) (fun i => (v i)⁻)
  have hfree (v : Fin n → ℝ) : free (lift v) = v := by
    funext i
    simpa only [free, lift, Fin.append_left, Fin.append_right] using posPart_sub_negPart (v i)
  have hnonneg (v : Fin n → ℝ) : ∀ i, 0 ≤ lift v i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [lift]
    · simpa only [lift, Fin.append_right] using negPart_nonneg (v j)
  have hleft (y : Fin m → ℝ) (i : Fin n) : (Aᵀ *ᵥ y) (Fin.castAdd n i) = -(Dᵀ *ᵥ y) i := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    simp only [A, Fin.append_left, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hright (y : Fin m → ℝ) (i : Fin n) : (Aᵀ *ᵥ y) (Fin.natAdd n i) = (Dᵀ *ᵥ y) i := by
    simp only [Matrix.mulVec, Matrix.transpose_apply]
    simp only [A, Fin.append_right]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := hne
    have hlift : A *ᵥ lift v ≤ p := (hfeas _).2 (by rwa [hfree])
    have hbd (z : Fin (n + n) → ℝ) (hz : A *ᵥ z ≤ p) : e ⬝ᵥ z ≤ t := by
      rw [hval]
      exact h _ ((hfeas _).1 hz)
    obtain ⟨z, y, -, hz, hy, hdual, hobj⟩ :=
      LPDuality.strong_linear_programming_duality A p e ⟨lift v, hnonneg v, hlift⟩
        ⟨t, fun z _ hz => hbd z hz⟩
    refine ⟨y, hy, hobj ▸ hbd z hz, funext fun i => ?_⟩
    have hi₁ : c i ≤ -(Dᵀ *ᵥ y) i := by
      simpa only [e, Fin.append_left, hleft] using hdual (Fin.castAdd n i)
    have hi₂ : (-c) i ≤ (Dᵀ *ᵥ y) i := by
      simpa only [e, Fin.append_right, hright] using hdual (Fin.natAdd n i)
    change (Dᵀ *ᵥ y) i = -c i
    exact le_antisymm (by linarith only [hi₁]) hi₂
  · rintro ⟨y, hy, hpy, hdual⟩ v hv
    have hAy : ∀ i, e i ≤ (Aᵀ *ᵥ y) i := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [e, hleft, hdual]
      · rw [hright y j, hdual]
        exact (Fin.append_right c (-c) j).le
    have hlift : A *ᵥ lift v ≤ p := (hfeas _).2 (by rwa [hfree])
    have hle := LPWeakDuality.weak_linear_programming_duality A p e (hnonneg v) hlift hy hAy
    rw [hval, hfree] at hle
    exact hle.trans hpy

-- Compute the maximum by taking the endpoint with the sign of each coefficient.
private theorem box_bound_iff {n l : ℕ} (r : Fin l → ℝ) (hr : 0 ≤ r)
    (a₀ x : Fin n → ℝ) (a : Fin l → Fin n → ℝ) (b₀ : ℝ) :
    (∀ ζ ∈ Set.Icc (-r) r, (a₀ + ∑ i, ζ i • a i) ⬝ᵥ x ≤ b₀) ↔
      a₀ ⬝ᵥ x + ∑ i, r i * |a i ⬝ᵥ x| ≤ b₀ := by
  simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  constructor
  · intro h
    let ζ (i : Fin l) : ℝ := if 0 ≤ a i ⬝ᵥ x then r i else -r i
    have hζ : ζ ∈ Set.Icc (-r) r := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · change -r i ≤ ζ i
        dsimp only [ζ]
        split_ifs
        · exact (neg_nonpos.mpr (hr i)).trans (hr i)
        · exact le_rfl
      · change ζ i ≤ r i
        dsimp only [ζ]
        split_ifs
        · exact le_rfl
        · exact (neg_nonpos.mpr (hr i)).trans (hr i)
    have hterm (i : Fin l) : ζ i * (a i ⬝ᵥ x) = r i * |a i ⬝ᵥ x| := by
      by_cases hi : 0 ≤ a i ⬝ᵥ x
      · simp [ζ, hi, abs_of_nonneg hi]
      · simp [ζ, hi, abs_of_neg (lt_of_not_ge hi), mul_neg, neg_mul]
    simpa only [hterm] using h ζ hζ
  · intro h ζ hζ
    refine (add_le_add (le_refl (a₀ ⬝ᵥ x)) (Finset.sum_le_sum fun i _ => ?_)).trans h
    have hi : |ζ i| ≤ r i := abs_le.mpr ⟨hζ.1 i, hζ.2 i⟩
    calc ζ i * (a i ⬝ᵥ x) ≤ |ζ i * (a i ⬝ᵥ x)| := le_abs_self _
      _ = |ζ i| * |a i ⬝ᵥ x| := abs_mul _ _
      _ ≤ r i * |a i ⬝ᵥ x| := mul_le_mul_of_nonneg_right hi (abs_nonneg _)

private theorem polyhedral_bound_iff {m n l k : ℕ}
    (P : Matrix (Fin m) (Fin l) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ) (p : Fin m → ℝ)
    (a₀ x : Fin n → ℝ) (a : Fin l → Fin n → ℝ) (b₀ : ℝ) (b : Fin l → ℝ)
    (hne : ∃ ζ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p) :
    (∀ ζ, (∃ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p) →
      (a₀ + ∑ i, ζ i • a i) ⬝ᵥ x ≤ b₀ + ζ ⬝ᵥ b) ↔
      ∃ y, 0 ≤ y ∧ p ⬝ᵥ y + a₀ ⬝ᵥ x ≤ b₀ ∧ Qᵀ *ᵥ y = 0 ∧
        ∀ i, (Pᵀ *ᵥ y) i + a i ⬝ᵥ x = b i := by
  let D : Matrix (Fin m) (Fin (l + k)) ℝ := fun j => Fin.append (P j) (Q j)
  let d : Fin l → ℝ := fun i => a i ⬝ᵥ x - b i
  let c : Fin (l + k) → ℝ := Fin.append d 0
  have hD (ζ : Fin l → ℝ) (u : Fin k → ℝ) : D *ᵥ Fin.append ζ u = P *ᵥ ζ + Q *ᵥ u := by
    funext j
    simp only [D, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      Pi.add_apply]
  have hc (ζ : Fin l → ℝ) (u : Fin k → ℝ) : c ⬝ᵥ Fin.append ζ u = d ⬝ᵥ ζ := by
    simp [c, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hbound (ζ : Fin l → ℝ) :
      ((a₀ + ∑ i, ζ i • a i) ⬝ᵥ x ≤ b₀ + ζ ⬝ᵥ b) ↔ d ⬝ᵥ ζ ≤ b₀ - a₀ ⬝ᵥ x := by
    rw [show d = (fun i => a i ⬝ᵥ x) - b from rfl, sub_dotProduct,
      dotProduct_comm (fun i => a i ⬝ᵥ x) ζ, dotProduct_comm b ζ]
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    change (_ + ∑ i, ζ i * (a i ⬝ᵥ x) ≤ _) ↔ (∑ i, ζ i * (a i ⬝ᵥ x)) - _ ≤ _
    constructor <;> intro h <;> linarith
  have hne' : ∃ v, 0 ≤ D *ᵥ v + p := by
    obtain ⟨ζ, u, h⟩ := hne
    exact ⟨Fin.append ζ u, by rwa [hD]⟩
  have hrows (y : Fin m → ℝ) : Dᵀ *ᵥ y = -c ↔ Qᵀ *ᵥ y = 0 ∧
      ∀ i, (Pᵀ *ᵥ y) i + a i ⬝ᵥ x = b i := by
    have hl (i : Fin l) : (Dᵀ *ᵥ y) (Fin.castAdd k i) = (Pᵀ *ᵥ y) i := by
      simp only [Matrix.mulVec, Matrix.transpose_apply]
      simp only [D, Fin.append_left]
    have hr (i : Fin k) : (Dᵀ *ᵥ y) (Fin.natAdd l i) = (Qᵀ *ᵥ y) i := by
      simp only [Matrix.mulVec, Matrix.transpose_apply]
      simp only [D, Fin.append_right]
    constructor
    · intro h
      refine ⟨funext fun i => ?_, fun i => ?_⟩
      · simpa only [c, Pi.neg_apply, Fin.append_right, Pi.zero_apply, neg_zero, hr] using
          congrFun h (Fin.natAdd l i)
      · have hi := congrFun h (Fin.castAdd k i)
        simp only [c, Pi.neg_apply, Fin.append_left, hl, d] at hi
        linarith
    · rintro ⟨hQ, hP⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [c, Pi.neg_apply, Fin.append_left, hl, d]
        linarith [hP j]
      · simp [c, hr, hQ]
  have hcertificate : (∃ y : Fin m → ℝ, 0 ≤ y ∧ p ⬝ᵥ y ≤ b₀ - a₀ ⬝ᵥ x ∧ Dᵀ *ᵥ y = -c) ↔
      ∃ y : Fin m → ℝ, 0 ≤ y ∧ p ⬝ᵥ y + a₀ ⬝ᵥ x ≤ b₀ ∧ Qᵀ *ᵥ y = 0 ∧
        ∀ i, (Pᵀ *ᵥ y) i + a i ⬝ᵥ x = b i :=
    exists_congr fun y => and_congr_right fun _ => and_congr le_sub_iff_add_le (hrows y)
  simp_rw [hbound]
  rw [← hcertificate, ← free_lp_bound_iff D p c (b₀ - a₀ ⬝ᵥ x) hne']
  constructor
  · intro h v hv
    let ζ (i : Fin l) := v (Fin.castAdd k i)
    let u (i : Fin k) := v (Fin.natAdd l i)
    have hv' : Fin.append ζ u = v := Fin.append_castAdd_natAdd
    rw [← hv', hD] at hv
    rw [← hv', hc]
    exact h ζ ⟨u, hv⟩
  · rintro h ζ ⟨u, hu⟩
    have := h (Fin.append ζ u) (by rwa [hD])
    rwa [hc] at this

/-- **Robust counterparts for finite, box and polyhedral uncertainty.**

* For a finite nonempty set of scenarios $U$, a real-valued function $f$ (at a fixed decision)
  has maximum at most $t$ on $U$ if and only if $f(u) \le t$ for every $u \in U$.
* For real coefficient and decision vectors $a_0, a_i, x$, real bounds $b_0, b_i$, and real
  matrices $P, Q$ and vector $p$, assume the projected polyhedron
  $Z = \{\zeta : \exists u,\ P\zeta + Qu + p \ge 0\}$ is nonempty. The constraint
  $(a_0 + \sum_i \zeta_i a_i)^\mathsf{T} x \le b_0 + \sum_i \zeta_i b_i$ holds on $Z$ if and
  only if some $y \ge 0$ satisfies $p^\mathsf{T}y + a_0^\mathsf{T}x \le b_0$,
  $Q^\mathsf{T}y = 0$, and $(P^\mathsf{T}y)_i + a_i^\mathsf{T}x = b_i$ for every $i$.
  Vector inequalities are componentwise; $\zeta$ and $u$ are unrestricted in sign.
  This is Theorem 1.3.4, equations (1.3.10) and (1.3.12), in Aharon Ben-Tal, Laurent El Ghaoui and
  Arkadi Nemirovski, *Robust Optimization*, for the nonnegative orthant (Corollary 1.3.5(i)).
* For a box $-r_i \le \zeta_i \le r_i$ with each $r_i \ge 0$ and an unperturbed right-hand side
  ($b_i = 0$), the constraint holds on the box if and only if
  $a_0^\mathsf{T}x + \sum_i r_i |a_i^\mathsf{T}x| \le b_0$. This includes the unit box by
  taking all $r_i = 1$, as well as zero radii and the zero-dimensional box (empty sum). -/
public theorem robust_counterparts :
    (∀ {Ω : Type*} (U : Finset Ω) (hU : U.Nonempty) (f : Ω → ℝ) (t : ℝ),
      U.sup' hU f ≤ t ↔ ∀ u ∈ U, f u ≤ t) ∧
    (∀ {m n l k : ℕ} (P : Matrix (Fin m) (Fin l) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ)
      (p : Fin m → ℝ) (a₀ x : Fin n → ℝ) (a : Fin l → Fin n → ℝ) (b₀ : ℝ) (b : Fin l → ℝ),
      (∃ ζ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p) →
      ((∀ ζ, (∃ u, 0 ≤ P *ᵥ ζ + Q *ᵥ u + p) →
        (a₀ + ∑ i, ζ i • a i) ⬝ᵥ x ≤ b₀ + ζ ⬝ᵥ b) ↔
        ∃ y, 0 ≤ y ∧ p ⬝ᵥ y + a₀ ⬝ᵥ x ≤ b₀ ∧ Qᵀ *ᵥ y = 0 ∧
          ∀ i, (Pᵀ *ᵥ y) i + a i ⬝ᵥ x = b i)) ∧
    (∀ {n l : ℕ} (r : Fin l → ℝ), 0 ≤ r → ∀
      (a₀ x : Fin n → ℝ) (a : Fin l → Fin n → ℝ) (b₀ : ℝ),
      (∀ ζ ∈ Set.Icc (-r) r, (a₀ + ∑ i, ζ i • a i) ⬝ᵥ x ≤ b₀) ↔
        a₀ ⬝ᵥ x + ∑ i, r i * |a i ⬝ᵥ x| ≤ b₀) :=
  ⟨fun _ hU f _ => Finset.sup'_le_iff hU f, polyhedral_bound_iff, box_bound_iff⟩

end MathlibExt.Analysis.Convex.RobustLinearProgramming
