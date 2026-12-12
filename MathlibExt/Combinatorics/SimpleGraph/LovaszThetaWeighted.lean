/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LovaszThetaBody
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real

/-!
# The weighted Lovász theta number and its semidefinite programs

For a finite graph `G` with nonnegative integer vertex weights `w`, the weighted theta number
`ϑ(G, w)` is the supremum of `wᵀx` over the theta body `TH(G)` (`weightedTheta`). With
`J_w = √w √wᵀ` (`sqrtWeightMatrix`), its primal semidefinite program maximizes `⟨J_w, X⟩` over
positive semidefinite `X` of trace `1` vanishing on the edges (`IsThetaPrimalFeasible`,
`thetaPrimalValues`), and its dual minimizes `t` over symmetric `Z` with `tI - Z` positive
semidefinite, diagonal `w` and entries `√(w_u w_v)` at nonadjacent pairs (`IsThetaDualFeasible`,
`thetaDualValues`). Both programs are strictly feasible (`isThetaPrimalFeasible_smul_one`,
`posDef_smul_one`, `isThetaDualFeasible_sqrtWeightMatrix`, `posDef_sub_sqrtWeightMatrix`).

The weighted stability number `α(G, w)` and clique number `ω(G, w)` are the largest weights of a
stable set and of a clique (`weightedIndepNum`, `weightedCliqueNum`); the weighted clique cover
number `χ̄(G, w)` and the weighted chromatic number `χ(G, w)` are the least total multiplicity of
cliques, respectively stable sets, covering each vertex `v` at least `w(v)` times
(`weightedCliqueCoverNum`, `weightedChromaticNumber`).

## References

* M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988 (2nd corrected ed. 1993); read in the first edition, §9.3,
  (9.3.5)–(9.3.12), and §9.4, (9.4.1)–(9.4.2), as numbered there.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.LovaszTheta

open Matrix Finset

variable {V : Type*} [Fintype V]

/-- **Weighted theta number.** For a finite graph $G$ and nonnegative integer vertex weights $w$,
$\vartheta(G, w) = \sup \{ w^\top x : x \in \mathrm{TH}(G) \}$, the supremum of the linear
function $x \mapsto \sum_v w_v x_v$ over the theta body (`th`).

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.3.5) as numbered there, where the
maximum is taken. -/
noncomputable def weightedTheta (G : SimpleGraph V) (w : V → ℕ) : ℝ :=
  sSup ((fun x : V → ℝ => ∑ v, (w v : ℝ) * x v) '' th G)

/-- **The matrix $J_w$.** For vertex weights $w$, $J_w = \sqrt{w} (\sqrt{w})^\top$, the matrix
with entries $\sqrt{w_u} \sqrt{w_v}$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.3.8) as numbered there, where it is
written $W$. -/
noncomputable def sqrtWeightMatrix (w : V → ℕ) : Matrix V V ℝ :=
  fun u v => Real.sqrt (w u) * Real.sqrt (w v)

/-- **Feasible matrices of the primal theta program.** A real matrix $X$ indexed by the vertices is
feasible when $\operatorname{tr}(X) = 1$, $X_{uv} = 0$ for every edge $\{u, v\}$ of $G$, and $X$
is positive semidefinite.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.3.7) and (9.3.10) as numbered
there. -/
def IsThetaPrimalFeasible (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.trace = 1 ∧ (∀ u v, G.Adj u v → X u v = 0) ∧ X.PosSemidef

/-- **Values of the primal theta program.** The values $\langle J_w, X \rangle =
\sum_{u, v} (J_w)_{uv} X_{uv}$ at the feasible matrices $X$ (`IsThetaPrimalFeasible`).

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.3.10) as numbered there, where the
objective is written $\sqrt{w}^\top B \sqrt{w}$. -/
def thetaPrimalValues (G : SimpleGraph V) (w : V → ℕ) : Set ℝ :=
  {r | ∃ X : Matrix V V ℝ, IsThetaPrimalFeasible G X ∧
    r = ∑ u, ∑ v, sqrtWeightMatrix w u v * X u v}

/-- **Feasible points of the dual theta program.** A real $t$ and a real matrix $Z$ indexed by the
vertices are feasible when $Z$ is symmetric, $tI - Z$ is positive semidefinite, $Z_{vv} = w_v$
for every vertex $v$, and $Z_{uv} = \sqrt{w_u w_v}$ for all distinct nonadjacent $u$ and $v$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.3.7)–(9.3.9) as numbered there,
where $\vartheta_2(G, w)$ is the least largest eigenvalue of $A + W$ over the symmetric $A$
supported on the edges: such $Z = A + W$ and $t$ at least its largest eigenvalue. -/
def IsThetaDualFeasible [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ) (t : ℝ)
    (Z : Matrix V V ℝ) : Prop :=
  Z.IsSymm ∧ (t • (1 : Matrix V V ℝ) - Z).PosSemidef ∧ (∀ v, Z v v = w v) ∧
    ∀ u v, u ≠ v → ¬ G.Adj u v → Z u v = Real.sqrt ((w u : ℝ) * w v)

/-- **Values of the dual theta program.** The reals $t$ for which some matrix $Z$ makes $(t, Z)$
feasible (`IsThetaDualFeasible`).

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.3.9) as numbered there. -/
def thetaDualValues [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ) : Set ℝ :=
  {t | ∃ Z : Matrix V V ℝ, IsThetaDualFeasible G w t Z}

open Classical in
/-- **Weighted stability number.** $\alpha(G, w)$ is the largest total weight $\sum_{v \in S} w_v$
of a stable (independent) set $S$ of $G$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, §9.1 as numbered there. -/
noncomputable def weightedIndepNum (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  (Finset.filter (fun S : Finset V => G.IsIndepSet (↑S : Set V)) univ).sup fun S => ∑ v ∈ S, w v

open Classical in
/-- **Weighted clique number.** $\omega(G, w)$ is the largest total weight $\sum_{v \in Q} w_v$ of
a clique $Q$ of $G$.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, §9.2 as numbered there. -/
noncomputable def weightedCliqueNum (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  (Finset.filter (fun Q : Finset V => G.IsClique (↑Q : Set V)) univ).sup fun Q => ∑ v ∈ Q, w v

open Classical in
/-- **Weighted clique cover number.** $\bar\chi(G, w)$ is the least $\sum_Q \lambda_Q$ over the
families of nonnegative integers $\lambda_Q$, one for each vertex set $Q$, with $\lambda_Q = 0$
unless $Q$ is a clique of $G$, such that $\sum_{Q \ni v} \lambda_Q \ge w_v$ for every vertex $v$:
the least number of cliques, counted with multiplicity, covering each vertex $v$ at least $w_v$
times.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.4.2) as numbered there. -/
noncomputable def weightedCliqueCoverNum (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {k | ∃ m : Finset V → ℕ, (∀ Q, m Q ≠ 0 → G.IsClique (Q : Set V)) ∧
    (∀ v, w v ≤ ∑ Q ∈ univ.filter (fun Q => v ∈ Q), m Q) ∧ ∑ Q, m Q = k}

open Classical in
/-- **Weighted chromatic number.** $\chi(G, w)$ is the least $\sum_S \lambda_S$ over the families
of nonnegative integers $\lambda_S$, one for each vertex set $S$, with $\lambda_S = 0$ unless $S$
is a stable set of $G$, such that $\sum_{S \ni v} \lambda_S \ge w_v$ for every vertex $v$: the
least number of stable sets, counted with multiplicity, covering each vertex $v$ at least $w_v$
times. With all weights $1$ it is the chromatic number.

Source: M. Grötschel, L. Lovász and A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, Springer, 1988; read in the first edition, (9.4.1) as numbered there. -/
noncomputable def weightedChromaticNumber (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf {k | ∃ m : Finset V → ℕ, (∀ S, m S ≠ 0 → G.IsIndepSet (S : Set V)) ∧
    (∀ v, w v ≤ ∑ S ∈ univ.filter (fun S => v ∈ S), m S) ∧ ∑ S, m S = k}

/-! ### Strict feasibility (Slater's condition) -/

/-- **The primal theta program is strictly feasible.** For a graph $G$ on a nonempty finite vertex
set of $n$ vertices, $X = \frac{1}{n} I$ is a feasible matrix of the primal theta program.

Source: the strictly feasible point of the planned page "Lovász theta semidefinite optimization
on perfect graphs"; derived here. -/
theorem isThetaPrimalFeasible_smul_one [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    IsThetaPrimalFeasible G ((1 / (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ)) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, fun u v huv => ?_, ?_⟩
  · rw [trace_smul, trace_one, smul_eq_mul]
    field_simp
  · simp [one_apply_ne huv.ne]
  · exact PosSemidef.one.smul (by positivity)

/-- **The primal Slater point is positive definite.** For a nonempty finite vertex set of $n$
vertices, $\frac{1}{n} I \succ 0$.

Derived here. -/
theorem posDef_smul_one [DecidableEq V] [Nonempty V] :
    ((1 / (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ)).PosDef :=
  PosDef.one.smul (by positivity)

omit [Fintype V] in
/-- **The dual theta program is strictly feasible.** For every real $t$, $Z = J_w$ satisfies the
equality constraints of the dual theta program, and $(t, J_w)$ is feasible as soon as
$tI - J_w$ is positive semidefinite (`posDef_sub_sqrtWeightMatrix`).

Derived here. -/
theorem isThetaDualFeasible_sqrtWeightMatrix [DecidableEq V] (G : SimpleGraph V) (w : V → ℕ)
    {t : ℝ} (ht : (t • (1 : Matrix V V ℝ) - sqrtWeightMatrix w).PosSemidef) :
    IsThetaDualFeasible G w t (sqrtWeightMatrix w) := by
  refine ⟨?_, ht, fun v => ?_, fun u v _ _ => ?_⟩
  · ext u v
    simp [sqrtWeightMatrix, mul_comm]
  · simp [sqrtWeightMatrix]
  · simp [sqrtWeightMatrix, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- **The dual Slater point.** For every real $t > \sum_v w_v$, the matrix $tI - J_w$ is positive
definite: for $x \ne 0$, $x^\top (tI - J_w) x = t \lVert x \rVert^2 - (\sqrt{w}^\top x)^2 \ge
(t - \sum_v w_v) \lVert x \rVert^2 > 0$ by the Cauchy–Schwarz inequality.

Source: the strictly feasible point $t I - J_w \succ 0$, $t > \sum_v w_v$, of the planned page
"Lovász theta semidefinite optimization on perfect graphs"; derived here. -/
theorem posDef_sub_sqrtWeightMatrix [DecidableEq V] (w : V → ℕ) {t : ℝ}
    (ht : (∑ v, (w v : ℝ)) < t) : (t • (1 : Matrix V V ℝ) - sqrtWeightMatrix w).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · ext u v
    by_cases huv : u = v
    · subst huv
      simp [sqrtWeightMatrix]
    · simp [sqrtWeightMatrix, one_apply_ne huv, one_apply_ne (Ne.symm huv), mul_comm]
  · have hquad : star x ⬝ᵥ ((t • (1 : Matrix V V ℝ) - sqrtWeightMatrix w) *ᵥ x) =
        t * ∑ v, x v ^ 2 - (∑ v, Real.sqrt (w v) * x v) ^ 2 := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        star_trivial, smul_eq_mul]
      congr 1
      · simp [dotProduct, sq]
      · simp only [dotProduct, mulVec, sqrtWeightMatrix, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        ring
    rw [hquad]
    have hcs : (∑ v, Real.sqrt (w v) * x v) ^ 2 ≤ (∑ v, (w v : ℝ)) * ∑ v, x v ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun v => Real.sqrt (w v)) x
      simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using this
    have hpos : 0 < ∑ v, x v ^ 2 := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
      have hv' : x v ≠ 0 := by simpa using hv
      exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hv')))
        (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ v))
    nlinarith
end MathlibExt.Combinatorics.SimpleGraph.LovaszTheta
