/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# Deterministic equivalent of a two-stage stochastic linear program

For a nonempty first-stage polyhedron, finitely many scenarios with nonnegative weights summing
to one, and feasible, bounded-below real linear recourse at every feasible first-stage decision
in every scenario, the shared-decision linear program has the same infimum as the two-stage
problem. The correspondence of minimizers and a strict scenario-dependent relaxation are included.

## References

* Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński, *Lectures on Stochastic
  Programming: Modeling and Theory*, MPS-SIAM Series on Optimization 9, SIAM and MPS (2009),
  §1.3.1, pp. 9–10, equations (1.23)–(1.25), for the finite-demand inventory special case.
  <https://bpb-us-e1.wpmucdn.com/sites.gatech.edu/dist/4/1470/files/2021/03/SPbook.pdf>
-/

public section

namespace MathlibExt.Analysis.Convex.LPDuality

open scoped BigOperators Matrix

-- Apply public LP duality to the two inequalities encoding the recourse equality.
private lemma exists_recourse_cost_eq_sInf {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (r : Fin m → ℝ) (q : Fin d → ℝ)
    (hfeas : {y | W *ᵥ y = r ∧ 0 ≤ y}.Nonempty)
    (hbdd : BddBelow ((fun y => q ⬝ᵥ y) '' {y | W *ᵥ y = r ∧ 0 ≤ y})) :
    ∃ y, W *ᵥ y = r ∧ 0 ≤ y ∧
      q ⬝ᵥ y = sInf ((fun z => q ⬝ᵥ z) '' {z | W *ᵥ z = r ∧ 0 ≤ z}) := by
  let B : Matrix (Fin (m + m)) (Fin d) ℝ :=
    Matrix.of (fun j i => Fin.append (fun k => W k i) (fun k => -W k i) j)
  let b := Fin.append r (-r)
  have hblock (y : Fin d → ℝ) : (∀ j, (B *ᵥ y) j ≤ b j) ↔ W *ᵥ y = r := by
    have left (i : Fin m) : (B *ᵥ y) (Fin.castAdd m i) ≤ b (Fin.castAdd m i) ↔
        (W *ᵥ y) i ≤ r i := by
      simp only [B, b, Matrix.mulVec, Matrix.of_apply, Fin.append_left]
    have right (i : Fin m) : (B *ᵥ y) (Fin.natAdd m i) ≤ b (Fin.natAdd m i) ↔
        r i ≤ (W *ᵥ y) i := by
      simp only [B, b, Matrix.mulVec, Matrix.of_apply, Fin.append_right,
        ← Pi.neg_def, neg_dotProduct, Pi.neg_apply, neg_le_neg_iff]
    constructor
    · intro h
      exact funext fun i => le_antisymm ((left i).mp (h _)) ((right i).mp (h _))
    · intro h j
      refine Fin.addCases (fun i => (left i).mpr (congrFun h i).le)
        (fun i => (right i).mpr (congrFun h i).ge) j
  obtain ⟨y₀, hWy₀, hy₀⟩ := hfeas
  obtain ⟨l, hl⟩ := hbdd
  obtain ⟨y, u, hy, hBy, hu, hBu, hvalue⟩ :=
    strong_linear_programming_duality B b (-q) ⟨y₀, hy₀, (hblock y₀).mpr hWy₀⟩
      ⟨-l, fun z hz hBz => by
        rw [neg_dotProduct, neg_le_neg_iff]
        exact hl ⟨z, ⟨(hblock z).mp hBz, hz⟩, rfl⟩⟩
  have hWy := (hblock y).mp hBy
  refine ⟨y, hWy, hy, Eq.symm (IsLeast.csInf_eq ?_)⟩
  refine ⟨⟨y, ⟨hWy, hy⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, ⟨hWz, hz⟩, rfl⟩
  have hle := LPWeakDuality.weak_linear_programming_duality B b (-q)
    hz ((hblock z).mpr hWz) hu hBu
  rw [← hvalue, neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle
  exact hle

/-- **Deterministic equivalent of a two-stage stochastic linear program.** Let $s$ range over a
finite scenario type and let $p_s\ge 0$ with $\sum_s p_s=1$. For real finite-dimensional data
(with possibly different recourse dimensions in different scenarios), let $X=\{x:Ax\le b\}$
be nonempty. The first-stage variables have no sign restriction other than the constraints of $X$.
For every $x\in X$ and every $s$, assume $Y_s(x)=\{y:W_sy=h_s-T_sx,\ y\ge0\}$ is nonempty and
$q_s^\mathsf{T}y$ is bounded below on $Y_s(x)$. Define $Q_s(x)$ as the real infimum of these
recourse costs. All vector inequalities are componentwise.

The extended-real infimum of $c^\mathsf{T}x+\sum_s p_s Q_s(x)$ on $X$ is the same as that of
$c^\mathsf{T}x+\sum_s p_s q_s^\mathsf{T}y_s$ on the feasible tuples with one common $x\in X$ and
$y_s\in Y_s(x)$ for every $s$. A feasible tuple minimizes the joint cost exactly when $x$
minimizes the first-stage objective and $q_s^\mathsf{T}y_s=Q_s(x)$ for every $s$ with $p_s>0$.
Every first-stage minimizer lifts to a joint minimizer. Zero-weight scenarios still require
feasibility but need not minimize their recourse cost. Neither outer problem is assumed to be
bounded below.

Allowing $x_s\in X$ and $y_s\in Y_s(x_s)$ for each $s$, with cost
$\sum_s p_s(c^\mathsf{T}x_s+q_s^\mathsf{T}y_s)$, gives an infimum no larger than the common-$x$
infimum. In the scalar example $X=[0,1]$, $c=0$, and two equally weighted scenarios with
$y_0=x$ and $y_1=1-x$ (both nonnegative, both unit cost), the relaxed and common infima are
$0$ and $1/2$, respectively, so the relaxation is strict. Each scalar recourse set in this
example is nonempty and bounded below at every $x\in X$.

The inventory special case is in Shapiro, Dentcheva, and Ruszczyński, *Lectures on Stochastic
Programming: Modeling and Theory* (2009), §1.3.1, pp. 9–10, equations (1.23)–(1.25). -/
theorem two_stage_deterministic_equivalent :
    (∀ {S : Type*} [Fintype S] {n k : ℕ} {m d : S → ℕ}
      (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) (c : Fin n → ℝ)
      (W : (s : S) → Matrix (Fin (m s)) (Fin (d s)) ℝ)
      (h : (s : S) → Fin (m s) → ℝ) (T : (s : S) → Matrix (Fin (m s)) (Fin n) ℝ)
      (q : (s : S) → Fin (d s) → ℝ) (p : S → ℝ),
      let X : Set (Fin n → ℝ) := {x | A *ᵥ x ≤ b}
      let Y (s : S) (x : Fin n → ℝ) : Set (Fin (d s) → ℝ) :=
        {y | W s *ᵥ y = h s - T s *ᵥ x ∧ 0 ≤ y}
      let Q (s : S) (x : Fin n → ℝ) := sInf ((fun y => q s ⬝ᵥ y) '' Y s x)
      let F (x : Fin n → ℝ) := c ⬝ᵥ x + ∑ s, p s * Q s x
      let J : Set ((Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :=
        {z | z.1 ∈ X ∧ ∀ s, z.2 s ∈ Y s z.1}
      let G (z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :=
        c ⬝ᵥ z.1 + ∑ s, p s * (q s ⬝ᵥ z.2 s)
      let R : Set ((S → Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :=
        {z | ∀ s, z.1 s ∈ X ∧ z.2 s ∈ Y s (z.1 s)}
      let H (z : (S → Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :=
        ∑ s, p s * (c ⬝ᵥ z.1 s + q s ⬝ᵥ z.2 s)
      (∀ s, 0 ≤ p s) → (∑ s, p s) = 1 → X.Nonempty →
      (∀ x ∈ X, ∀ s, (Y s x).Nonempty ∧ BddBelow ((fun y => q s ⬝ᵥ y) '' Y s x)) →
      (⨅ x : X, (F x : EReal)) = (⨅ z : J, (G z : EReal)) ∧
      (∀ z ∈ J, IsMinOn G J z ↔
        IsMinOn F X z.1 ∧ ∀ s, 0 < p s → q s ⬝ᵥ z.2 s = Q s z.1) ∧
      (∀ x ∈ X, IsMinOn F X x → ∃ y, (x, y) ∈ J ∧ IsMinOn G J (x, y)) ∧
      (⨅ z : R, (H z : EReal)) ≤ (⨅ z : J, (G z : EReal))) ∧
    (let X := Set.Icc (0 : ℝ) 1
     let Y (s : Fin 2) (x : ℝ) : Set ℝ := {y | y = (if s = 0 then x else 1 - x) ∧ 0 ≤ y}
     let C (y : Fin 2 → ℝ) := ∑ s, (1 / 2 : ℝ) * y s
     let J : Set (ℝ × (Fin 2 → ℝ)) := {z | z.1 ∈ X ∧ ∀ s, z.2 s ∈ Y s z.1}
     let R : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {z | ∀ s, z.1 s ∈ X ∧ z.2 s ∈ Y s (z.1 s)}
     let V := ⨅ z : J, (C z.val.2 : EReal)
     let Vrel := ⨅ z : R, (C z.val.2 : EReal)
     (∀ x ∈ X, ∀ s, (Y s x).Nonempty ∧ BddBelow (Y s x)) ∧
       V = ((1 / 2 : ℝ) : EReal) ∧ Vrel = 0 ∧ Vrel < V) := by
  constructor
  · intro S _ n k m d A b c W h T q p X Y Q F J G R H hp hp_sum _ hrec
    classical
    have hchoose (x : Fin n → ℝ) (hx : x ∈ X) :
        ∃ y, (x, y) ∈ J ∧ ∀ s, q s ⬝ᵥ y s = Q s x := by
      have hs (s : S) : ∃ y ∈ Y s x, q s ⬝ᵥ y = Q s x := by
        obtain ⟨y, heq, hy, hcost⟩ := exists_recourse_cost_eq_sInf (W s) (h s - T s *ᵥ x)
          (q s) (hrec x hx s).1 (hrec x hx s).2
        exact ⟨y, ⟨heq, hy⟩, hcost⟩
      choose y hy heq using hs
      exact ⟨y, ⟨hx, hy⟩, heq⟩
    have hcost {z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} (hz : z ∈ J) (s : S) :
        Q s z.1 ≤ q s ⬝ᵥ z.2 s :=
      csInf_le (hrec z.1 hz.1 s).2 ⟨z.2 s, hz.2 s, rfl⟩
    have hle {z} (hz : z ∈ J) : F z.1 ≤ G z := by
      exact add_le_add_right (Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hcost hz s) (hp s)) _
    have heq {z} (hz : z ∈ J) :
        F z.1 = G z ↔ ∀ s, 0 < p s → q s ⬝ᵥ z.2 s = Q s z.1 := by
      constructor
      · intro eq s hps
        by_contra hne
        have hlt : F z.1 < G z := by
          refine add_lt_add_right (Finset.sum_lt_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (hcost hz i) (hp i)) ?_) _
          exact ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hcost hz s) (Ne.symm hne)) hps⟩
        exact hlt.ne eq
      · intro hs
        apply congrArg (c ⬝ᵥ z.1 + ·)
        apply Finset.sum_congr rfl
        intro s _
        rcases (hp s).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · rw [hs s hpos]
    have hlift (x : Fin n → ℝ) (hx : x ∈ X) : ∃ y, (x, y) ∈ J ∧ F x = G (x, y) := by
      obtain ⟨y, hy, hycost⟩ := hchoose x hx
      exact ⟨y, hy, (heq hy).mpr fun s _ => hycost s⟩
    refine ⟨le_antisymm ?_ ?_, ?_, ?_, ?_⟩
    · apply le_iInf
      intro z
      exact (iInf_le _ ⟨z.val.1, z.property.1⟩).trans (EReal.coe_le_coe_iff.mpr (hle z.property))
    · apply le_iInf
      intro x
      obtain ⟨y, hy, huv⟩ := hlift x x.property
      rw [huv]
      exact iInf_le (fun z : J => (G z : EReal)) ⟨(x, y), hy⟩
    · intro z hz
      simp only [isMinOn_iff]
      constructor
      · intro hmin
        obtain ⟨y, hy, huv⟩ := hlift z.1 hz.1
        have hmatch : F z.1 = G z := le_antisymm (hle hz) (huv ▸ hmin _ hy)
        refine ⟨?_, (heq hz).mp hmatch⟩
        intro x hx
        obtain ⟨y', hy', hv⟩ := hlift x hx
        rw [hmatch, hv]
        exact hmin _ hy'
      · rintro ⟨hmin, hs⟩ z' hz'
        rw [← (heq hz).mpr hs]
        exact (hmin _ hz'.1).trans (hle hz')
    · intro x hx hmin
      obtain ⟨y, hy, hxy⟩ := hlift x hx
      refine ⟨y, hy, isMinOn_iff.mpr fun z hz => ?_⟩
      rw [← hxy]
      exact ((isMinOn_iff.mp hmin) _ hz.1).trans (hle hz)
    · apply le_iInf
      intro z
      let z' : R := ⟨(fun _ => z.val.1, z.val.2), fun s => ⟨z.property.1, z.property.2 s⟩⟩
      have hz' : H z' = G z := by
        change (∑ s, p s * (c ⬝ᵥ z.val.1 + q s ⬝ᵥ z.val.2 s)) = G z
        simp only [G, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      rw [← hz']
      exact iInf_le _ z'
  · intro X Y C J R V Vrel
    refine ⟨?_, ?_⟩
    · intro x hx s
      have hx₀ : 0 ≤ x := hx.1
      have hx₁ : x ≤ 1 := hx.2
      refine ⟨⟨if s = 0 then x else 1 - x, rfl, ?_⟩, ⟨0, fun _ hy => hy.2⟩⟩
      split_ifs
      · exact hx₀
      · exact sub_nonneg.mpr hx₁
    have hJ (z : J) : C z.val.2 = 1 / 2 := by
      have h₀ : z.val.2 0 = z.val.1 := by simpa [Y] using (z.property.2 0).1
      have h₁ : z.val.2 1 = 1 - z.val.1 := by simpa [Y] using (z.property.2 1).1
      rw [show C z.val.2 = (1 / 2 : ℝ) * z.val.2 0 + (1 / 2 : ℝ) * z.val.2 1 by
        simp [C, Fin.sum_univ_two], h₀, h₁]
      ring
    let j : J := ⟨(0, fun s => if s = 0 then 0 else 1), by
      refine ⟨Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, fun s => ?_⟩
      by_cases hs : s = 0 <;> simp [Y, hs]⟩
    let r : R := ⟨(fun s => if s = 0 then 0 else 1, 0), fun s => by
      by_cases hs : s = 0 <;> simp [X, Y, hs]⟩
    have hV : V = ((1 / 2 : ℝ) : EReal) := by
      apply le_antisymm
      · simpa only [hJ j] using (iInf_le (fun z : J => (C z.val.2 : EReal)) j)
      · exact le_iInf fun z => by rw [hJ z]
    have hR (z : R) : 0 ≤ C z.val.2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (by norm_num) (z.property s).2.2
    have hr : C r.val.2 = 0 := by simp [r, C]
    have hVrel : Vrel = 0 := by
      apply le_antisymm
      · simpa only [hr, EReal.coe_zero] using (iInf_le (fun z : R => (C z.val.2 : EReal)) r)
      · exact le_iInf fun z => by exact_mod_cast hR z
    refine ⟨hV, hVrel, ?_⟩
    rw [hV, hVrel, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num

end MathlibExt.Analysis.Convex.LPDuality
