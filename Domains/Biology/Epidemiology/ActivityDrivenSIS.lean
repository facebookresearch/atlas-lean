/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import MathlibExt.LinearAlgebra.Matrix.BlockAntiDiagonal
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.LinearAlgebra.Matrix.ShiftedResolvent
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Degree-based mean-field threshold of the activity-driven SIS epidemic

In the activity-driven SIS (A-SIS) epidemic of Hota, Sneh and Gupta, each of `n` nodes is
susceptible or infected, and the nodes are grouped into degree classes. At each step a node of
class `d` activates with probability `π_{d,S}` if it is susceptible and `π_{d,X}` if it is
infected, and an active node of degree `deg d` connects to `deg d` of the other `n - 1` nodes,
chosen uniformly; infection passes along each edge with probability `β`, and an infected node
recovers with probability `δ`. With `m_d` the fraction of the nodes in class `d` and
`d̄ = deg d / (n - 1)`, the degree-based mean-field (DBMF) approximation updates the infected
fractions `x_d` by (`Parameters.dbmfMap`)

  `x_d ↦ (1 - δ) x_d + (1 - x_d) ∑_t B_{dt} x_t`, with
  `B_{dt} = n m_t β [1 - (1 - π_{d,S} d̄) (1 - π_{t,X} t̄)]`,

and its threshold matrix is `F = (1 - δ) I + B` (`Parameters.thresholdMatrix`). The spectral
radius `ρ(F)` is `spectralRadius ℂ (F.map (algebraMap ℝ ℂ))`, the largest modulus of a complex
eigenvalue of `F`, as in `MathlibExt.LinearAlgebra.Matrix.MMatrix`. The classes form any finite
type `ι`, with degrees `deg : ι → ℕ` (distinct classes may have the same degree), and
`d_avg = ∑_d m_d deg d` and `d_max = max_d deg d` are `Parameters.avgDegree` and
`Parameters.maxDegree`.

## Main results

* `dbmf_threshold`, the source's Proposition 4.4 with its stability read locally: let
  `0 < δ ≤ 1`, `β > 0`, `0 < π_{d,S} ≤ 1` and `0 < π_{d,X} ≤ 1`, let every `m_d > 0` with
  `∑_d m_d = 1`, and every `deg d < n`. If `ρ(F) ≤ 1`, then `0` is the only equilibrium in the box
  `[0, 1]^ι`, and it is locally asymptotically stable relative to the box. If `ρ(F) > 1`, then the
  equilibria in the box are exactly `0` and one `x*` with `x*_d > 0` for every class, and if
  moreover `δ + β (d_avg + d_max) ≤ 1`, the source's condition, then `x*` is locally
  asymptotically stable relative to the box.

The source also states that the box is invariant, that every orbit from the box tends to `0`
when `ρ(F) ≤ 1`, and that every orbit from the box other than `0` tends to `x*`, under its
conditions `β (d_avg + d_max) ≤ 1` and `δ + β (d_avg + d_max) ≤ 1`, under which the box need not
be invariant. These are derived here, not the source's, under the conditions with the factor
`n / (n - 1)`:

* `dbmf_mapsTo_box`: if `β n (d_avg + d_max) / (n - 1) ≤ 1`, the map sends the box into itself;
* `dbmf_disease_free_attracts`: if moreover `ρ(F) ≤ 1`, every orbit starting in the box tends to
  `0`;
* `dbmf_endemic_attracts`: if `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, every orbit starting in
  the box at a state other than `0` tends to `x*`.

Also derived here, and stated in no form in the source:

* `dbmf_endemic_stable`: if `δ + β (d_avg + d_max) ≤ 1`, the source's condition, `x*` is locally
  asymptotically stable in `ℝ^ι`, for perturbations anywhere in `ℝ^ι`;
* `dbmf_equilibrium_lt_one`: for `δ ≠ 0` every equilibrium in the box has `x_d < 1` for every
  class, so `0 < x*_d < 1`.

## Proof

Under the hypotheses of `dbmf_threshold`:

* If some class has positive degree, then `B_{dt} > 0` unless `deg d = deg t = 0`, so `F` is
  irreducible and `Matrix.IsIrreducible.perron_frobenius` gives positive Perron vectors.
* Below the threshold, a positive left eigenvector `w` of `F` for an eigenvalue `r` with
  `r ≤ ρ(F) ≤ 1` (`Matrix.le_spectralRadius_of_smul_le_mulVec`) gives
  `w ⬝ f(x) = r (w ⬝ x) - ∑_d w_d x_d (B x)_d`. At an equilibrium `x ≥ 0` the sum is
  `(r - 1) (w ⬝ x) ≤ 0`, so `x_d (B x)_d = 0` and `δ x_d² = (1 - x_d) x_d (B x)_d = 0` for every
  class. As `f` maps the box into `x ≥ 0`, `V(x) = w ⬝ x` does not increase on the box and
  decreases strictly in two steps away from `0`, and `{x ∈ [0, 1]^ι : V(x) < min_d w_d}` is
  invariant, which gives Lyapunov stability relative to the box. For a positive right
  eigenvector `v` of `F` for an eigenvalue at most `1`, `0 ≤ f(x) ≤ F x ≤ F (c v) ≤ c v` for
  `0 ≤ x ≤ c v`, so the order interval `[0, c v]` is invariant, and it lies in the box for small
  `c > 0`; as it is compact, every orbit from it tends to `0`. If every degree is `0`, then
  `f(x) = (1 - δ) x` and `v = w = 1` serve.
* Above the threshold some class has positive degree, as otherwise `F = (1 - δ) I`. A positive
  right eigenvector `v` of `F` for an eigenvalue `r`, which is `ρ(F) > 1`
  (`Matrix.spectralRadius_eq_of_perron`), makes `ε v`, for small `ε > 0`, a subsolution of
  `g(x)_d = (B x)_d / (δ + (B x)_d)`, which is monotone on `x ≥ 0` and has the same fixed points
  as `f` there; the increasing iterates of `g` from `ε v` converge to an equilibrium `x*` with
  `0 < x* < 1`. A nonzero equilibrium in the box is positive, and since
  `g(c x) > c g(x)` for `0 < c < 1` and `B x > 0`, two positive equilibria are equal.
* Near `x*`, with `S = B x*` and `e = x - x*`,
  `f(x) - x* = (1 - δ - S) ∘ e + (1 - x*) ∘ (B e) - e ∘ (B e)`. If `|e| ≤ s x*` coordinatewise,
  then `|B e| ≤ s S`, and `(1 - x*_d) S_d = δ x*_d` gives
  `|f(x)_d - x*_d| ≤ s x*_d (|1 - δ - S_d| + δ + s S_d)`. Under `δ + β (d_avg + d_max) ≤ 1`,
  `S_d > 0` and `S_d` is less than the row sum of `B`, at most
  `β n (d_avg + d_max) / (n - 1) ≤ 2 β (d_avg + d_max) ≤ 2 (1 - δ)` as `n ≥ 2`, so
  `|1 - δ - S_d| + δ < 1`, and for small `s > 0` the map sends `{|x - x*| ≤ s x*}` into
  `{|x - x*| ≤ q s x*}` for some `q < 1`.
* At an equilibrium `δ x_d = (1 - x_d) (B x)_d`, so `x_d = 1` would make `δ = 0`.

With `β n (d_avg + d_max) / (n - 1) ≤ 1` as well:

* Each row sum of `B` is at most `β n (d_avg + d_max) / (n - 1) ≤ 1`, so `f` maps the box into
  itself, and as the box is compact, every orbit from it tends to `0` below the threshold.
* The condition `δ + β n (d_avg + d_max) / (n - 1) ≤ 1` makes `f` monotone on the box. Two steps
  take a nonzero state of the box to a positive one, which lies between `c x*` (for some `c > 0`)
  and `1`; the iterates of `c x*` and of `1` converge monotonically to equilibria other than `0`,
  hence to `x*`.

## Differences from the source

* The source's Proposition 4.4 assumes `β (d_avg + d_max) ≤ 1`, and `δ + β (d_avg + d_max) ≤ 1`
  for the stability of `x*`; its proof bounds the row sums of `B` by `β (d + d_avg)`, "where we
  assume n ≃ n−1" (Appendix A.2.2), replacing `n / (n - 1)` by `1`, and applies a theorem whose
  hypotheses make the box invariant. Under the source's conditions the box need not be invariant:
  the test file has an example with `β (d_avg + d_max) = 1` that sends `9/10` to `1.00116`, and
  one with `δ + β (d_avg + d_max) = 1` that sends `17/18` to `32079/32000`. So `dbmf_threshold`
  states the source's clauses whose proofs need no invariant box: the equilibria, and their local
  asymptotic stability, under the source's condition for `x*` and with none for `0`. The
  invariance of the box and the domains of attraction the box and the box without `0` are
  derived here, in separate declarations, under the conditions with the factor `n / (n - 1)`.
* The source calls `0` and `x*` asymptotically stable without defining stability, in the box.
  `dbmf_threshold` reads it as locally asymptotically stable relative to the box: in the test
  file's example with `ρ(F) = 1`, orbits from negative states near `0` reach norm `1`. For `x*`,
  stability in `ℝ^ι` (`dbmf_endemic_stable`) is derived here, not stated in the source.
* The source's degrees are those of the nodes, in `{1, 2, …, d_max}` (its Section 2), so every
  `m_d` is positive. Here every `m_d > 0` is assumed, and the classes generalise the source's:
  degree `0` is allowed, two classes may have the same degree, and `β ≤ 1` is not assumed.
  Without `m_d > 0` the endemic equilibrium need not attract every nonzero state of the box
  (test file: a class with no nodes).
* Equilibria are those in the box, as the source leaves its state space implicit: in the test
  file's example with an equilibrium outside the box, the map also fixes `(-5, 5/2)`.
* The source states `x*_d > 0`. `x*_d < 1`, for every equilibrium in the box when `δ ≠ 0`
  (`dbmf_equilibrium_lt_one`), is derived here, not stated in the source.

## References

* A. R. Hota, T. Sneh and K. Gupta, *Impacts of game-theoretic activation on epidemic spread over
  dynamical networks*, SIAM J. Control Optim. 60 (2022), S92–S118; arXiv:2011.00445v2: Section 2
  (degrees and their fractions), Definitions 4.1 and 4.3 (the model and its DBMF approximation
  (4.3)), Proposition 4.4, and Appendix A (Theorem A.2 and the proof of Proposition 4.4 in A.2.2).
-/

@[expose] public section

open Finset Set Filter Matrix
open scoped Topology

namespace Domains.Biology.Epidemiology.ActivityDrivenSIS

/-- **Parameters of the activity-driven SIS epidemic.** For a type `ι` of degree classes: the
number `n` of nodes; the parameters `β` and `δ`, which the model reads as the infection
probability along an edge and the recovery probability; and for each class `d`, the degree
`deg d` of its nodes, the parameter `m d`, which the model reads as the fraction of the nodes in
class `d`, and the parameters `πS d` and `πX d`, which the model reads as the activation
probabilities `π_{d,S}` of its susceptible nodes and `π_{d,X}` of its infected nodes. Any values
are allowed; each theorem states the hypotheses it uses.

Source: A. R. Hota, T. Sneh and K. Gupta, "Impacts of game-theoretic activation on epidemic
spread over dynamical networks", arXiv:2011.00445v2, Section 2 (the degrees `d ∈ 𝒟` and their
fractions `m_d`), Definition 4.1 (`β` and `δ`) and Definition 4.3 (`π_{d,S}` and `π_{d,X}`). -/
structure Parameters (ι : Type*) where
  /-- The number `n` of nodes. -/
  n : ℕ
  /-- The parameter `β`, read as the infection probability along an edge. -/
  β : ℝ
  /-- The parameter `δ`, read as the recovery probability. -/
  δ : ℝ
  /-- The degree of the nodes of each class. -/
  deg : ι → ℕ
  /-- The parameter `m_d` of each class, read as the fraction of the nodes in it. -/
  m : ι → ℝ
  /-- The parameter `π_{d,S}` of each class, read as the activation probability of its
  susceptible nodes. -/
  πS : ι → ℝ
  /-- The parameter `π_{d,X}` of each class, read as the activation probability of its infected
  nodes. -/
  πX : ι → ℝ

namespace Parameters

variable {ι : Type*} [Fintype ι] (P : Parameters ι)

-- `d̄ = deg d / (n - 1)` in `ℝ` for class `d` (`0` when `n = 1`, as `x / 0 = 0`).
noncomputable def degFrac (d : ι) : ℝ := P.deg d / (P.n - 1)

-- The matrix `B` with `B_{dt} = n m_t β [1 - (1 - π_{d,S} d̄) (1 - π_{t,X} t̄)]`.
noncomputable def infectionMatrix : Matrix ι ι ℝ := fun d t =>
  P.n * P.m t * P.β * (1 - (1 - P.πS d * P.degFrac d) * (1 - P.πX t * P.degFrac t))

/-- **Degree-based mean-field map of the activity-driven SIS epidemic.** For parameters `P` and
`x : ι → ℝ`, read as the infected fractions `x_d` of the classes, the next state has entries
`(1 - δ) x_d + (1 - x_d) ∑_t n m_t β [1 - (1 - π_{d,S} d̄) (1 - π_{t,X} t̄)] x_t`, where
`d̄ = deg d / (n - 1)`, with `n` and the degrees cast to `ℝ` and the convention `x / 0 = 0` (so
`d̄ = 0` when `n = 1`). The map is defined on all of `ℝ^ι`.

Source: A. R. Hota, T. Sneh and K. Gupta, arXiv:2011.00445v2, Definition 4.3, equation (4.3),
with activation probabilities constant in time. -/
noncomputable def dbmfMap (x : ι → ℝ) : ι → ℝ := fun d =>
  (1 - P.δ) * x d + (1 - x d) * (P.infectionMatrix *ᵥ x) d

/-- **Threshold matrix of the activity-driven SIS epidemic.** For parameters `P`, the matrix `F`
with entries `F_{dt} = δ_{dt} (1 - δ) + n m_t β [1 - (1 - π_{d,S} d̄) (1 - π_{t,X} t̄)]`, where
`δ_{dt}` is the Kronecker delta and `d̄ = deg d / (n - 1)` is as in `dbmfMap`.

Source: A. R. Hota, T. Sneh and K. Gupta, arXiv:2011.00445v2, Proposition 4.4 (the matrix
`F`). -/
noncomputable def thresholdMatrix [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 - P.δ) • (1 : Matrix ι ι ℝ) + P.infectionMatrix

-- The average degree `d_avg = ∑_d m_d deg d`.
noncomputable def avgDegree : ℝ := ∑ d, P.m d * P.deg d

-- The largest degree `d_max = max_d deg d` (`0` when `ι` is empty).
def maxDegree : ℕ := Finset.univ.sup P.deg

/-! ### The standing hypotheses and the entries of `B` -/

-- The standing hypotheses of `dbmf_threshold`: `0 < δ ≤ 1`, `β > 0`, `0 < π_{d,S} ≤ 1`,
-- `0 < π_{d,X} ≤ 1`, every `m_d > 0` with `∑_d m_d = 1`, and every `deg d < n`. The condition
-- `β n (d_avg + d_max) / (n - 1) ≤ 1` on the row sums is a separate hypothesis of the lemmas
-- that use it.
private structure Hyps : Prop where
  δ_pos : 0 < P.δ
  δ_le_one : P.δ ≤ 1
  β_pos : 0 < P.β
  πS_pos : ∀ d, 0 < P.πS d
  πS_le_one : ∀ d, P.πS d ≤ 1
  πX_pos : ∀ d, 0 < P.πX d
  πX_le_one : ∀ d, P.πX d ≤ 1
  m_pos : ∀ d, 0 < P.m d
  sum_m : ∑ d, P.m d = 1
  deg_lt : ∀ d, P.deg d < P.n

variable {P}

-- Under `Hyps`, a class `i` gives `1 ≤ n`.
private theorem Hyps.one_le_n (h : Hyps P) (i : ι) : (1 : ℝ) ≤ P.n := by
  have := h.deg_lt i
  exact_mod_cast Nat.one_le_of_lt this

-- Under `Hyps`, `0 ≤ d̄ ≤ 1` for every class, and `d̄ > 0` when `deg d ≥ 1`.
private theorem Hyps.degFrac_nonneg (h : Hyps P) (i : ι) : 0 ≤ P.degFrac i :=
  div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (h.one_le_n i))

private theorem Hyps.degFrac_le_one (h : Hyps P) (i : ι) : P.degFrac i ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sub_nonneg.2 (h.one_le_n i))
  have : P.deg i + 1 ≤ P.n := h.deg_lt i
  have : (P.deg i : ℝ) + 1 ≤ P.n := by exact_mod_cast this
  linarith

private theorem Hyps.degFrac_pos (h : Hyps P) {i : ι} (hi : 1 ≤ P.deg i) : 0 < P.degFrac i := by
  have h1 : (1 : ℝ) ≤ P.deg i := by exact_mod_cast hi
  have : P.deg i + 1 ≤ P.n := h.deg_lt i
  have h2 : (P.deg i : ℝ) + 1 ≤ P.n := by exact_mod_cast this
  exact div_pos (by linarith) (by linarith)

-- `d̄ = 0` when `deg d = 0` (any parameters).
omit [Fintype ι] in
private theorem degFrac_eq_zero {i : ι} (hi : P.deg i = 0) : P.degFrac i = 0 := by
  simp [degFrac, hi]

-- Under `Hyps`, `π_{d,S} d̄` and `π_{d,X} d̄` lie in `[0, 1]`.
private theorem Hyps.aS_mem (h : Hyps P) (i : ι) :
    0 ≤ P.πS i * P.degFrac i ∧ P.πS i * P.degFrac i ≤ 1 :=
  ⟨mul_nonneg (h.πS_pos i).le (h.degFrac_nonneg i),
    (mul_le_of_le_one_left (h.degFrac_nonneg i) (h.πS_le_one i)).trans (h.degFrac_le_one i)⟩

private theorem Hyps.bX_mem (h : Hyps P) (i : ι) :
    0 ≤ P.πX i * P.degFrac i ∧ P.πX i * P.degFrac i ≤ 1 :=
  ⟨mul_nonneg (h.πX_pos i).le (h.degFrac_nonneg i),
    (mul_le_of_le_one_left (h.degFrac_nonneg i) (h.πX_le_one i)).trans (h.degFrac_le_one i)⟩

-- Under `Hyps`, `n m_t β > 0`.
private theorem Hyps.coeff_pos (h : Hyps P) (t : ι) : 0 < (P.n : ℝ) * P.m t * P.β :=
  mul_pos (mul_pos (by linarith [h.one_le_n t]) (h.m_pos t)) h.β_pos

-- Under `Hyps`, `0 ≤ B_{dt} ≤ n m_t β (d̄ + t̄)`, and `B_{dt} > 0` when `deg d ≥ 1` or
-- `deg t ≥ 1`.
private theorem Hyps.infectionMatrix_nonneg (h : Hyps P) (d t : ι) :
    0 ≤ P.infectionMatrix d t := by
  obtain ⟨ha0, ha1⟩ := h.aS_mem d
  obtain ⟨hb0, hb1⟩ := h.bX_mem t
  refine mul_nonneg (h.coeff_pos t).le ?_
  have : (1 - P.πS d * P.degFrac d) * (1 - P.πX t * P.degFrac t) ≤ 1 :=
    (mul_le_of_le_one_left (by linarith) (by linarith)).trans (by linarith)
  linarith

private theorem Hyps.infectionMatrix_le (h : Hyps P) (d t : ι) :
    P.infectionMatrix d t ≤ P.n * P.m t * P.β * (P.degFrac d + P.degFrac t) := by
  obtain ⟨ha0, ha1⟩ := h.aS_mem d
  obtain ⟨hb0, hb1⟩ := h.bX_mem t
  refine mul_le_mul_of_nonneg_left ?_ (h.coeff_pos t).le
  have h1 : P.πS d * P.degFrac d ≤ P.degFrac d :=
    mul_le_of_le_one_left (h.degFrac_nonneg d) (h.πS_le_one d)
  have h2 : P.πX t * P.degFrac t ≤ P.degFrac t :=
    mul_le_of_le_one_left (h.degFrac_nonneg t) (h.πX_le_one t)
  nlinarith [mul_nonneg ha0 hb0]

private theorem Hyps.infectionMatrix_pos (h : Hyps P) {d t : ι}
    (hdt : 1 ≤ P.deg d ∨ 1 ≤ P.deg t) : 0 < P.infectionMatrix d t := by
  obtain ⟨ha0, ha1⟩ := h.aS_mem d
  obtain ⟨hb0, hb1⟩ := h.bX_mem t
  refine mul_pos (h.coeff_pos t) ?_
  rcases hdt with hd | ht
  · have ha : 0 < P.πS d * P.degFrac d := mul_pos (h.πS_pos d) (h.degFrac_pos hd)
    nlinarith
  · have hb : 0 < P.πX t * P.degFrac t := mul_pos (h.πX_pos t) (h.degFrac_pos ht)
    nlinarith

-- `B_{dt} = 0` when `deg d = deg t = 0` (any parameters).
omit [Fintype ι] in
private theorem infectionMatrix_eq_zero {d t : ι} (hd : P.deg d = 0) (ht : P.deg t = 0) :
    P.infectionMatrix d t = 0 := by
  simp [infectionMatrix, degFrac_eq_zero hd, degFrac_eq_zero ht]

-- Under `Hyps`, each row sum of `B` is at most `β n (d_avg + d_max) / (n - 1)`, hence at
-- most `1` when that is.
private theorem Hyps.sum_infectionMatrix_le (h : Hyps P) (d : ι) :
    ∑ t, P.infectionMatrix d t ≤ P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) := by
  calc ∑ t, P.infectionMatrix d t
      ≤ ∑ t, P.n * P.m t * P.β * (P.degFrac d + P.degFrac t) :=
        Finset.sum_le_sum fun t _ => h.infectionMatrix_le d t
    _ = P.β * P.n * (P.deg d + P.avgDegree) / (P.n - 1) := by
        simp only [degFrac, avgDegree]
        have hs : ∀ t, (P.n : ℝ) * P.m t * P.β * (P.deg d / (P.n - 1) + P.deg t / (P.n - 1)) =
            P.β * P.n * (P.deg d / (P.n - 1) * P.m t + P.m t * P.deg t / (P.n - 1)) :=
          fun t => by ring
        rw [Finset.sum_congr rfl fun t _ => hs t, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, h.sum_m, ← Finset.sum_div]
        ring
    _ ≤ P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) := by
        refine div_le_div_of_nonneg_right ?_ (sub_nonneg.2 (h.one_le_n d))
        have hle : (P.deg d : ℝ) ≤ P.maxDegree := by
          exact_mod_cast Finset.le_sup (f := P.deg) (Finset.mem_univ d)
        have : 0 ≤ P.β * P.n := mul_nonneg h.β_pos.le (by linarith [h.one_le_n d])
        nlinarith

private theorem Hyps.sum_infectionMatrix_le_one (h : Hyps P)
    (hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) (d : ι) :
    ∑ t, P.infectionMatrix d t ≤ 1 :=
  (h.sum_infectionMatrix_le d).trans hrow

-- Under `Hyps`, `δ + β n (d_avg + d_max) / (n - 1) ≤ 1` gives `β n (d_avg + d_max) / (n - 1) ≤ 1`.
private theorem Hyps.row_of (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) :
    P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1 := by
  linarith [h.δ_pos]

/-! ### Invariance of the box -/

-- Membership in the box `[0, 1]^ι`.
omit [Fintype ι] in
private theorem mem_box_iff {x : ι → ℝ} : x ∈ Icc (0 : ι → ℝ) 1 ↔ ∀ d, 0 ≤ x d ∧ x d ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun h d => ⟨h.1 d, h.2 d⟩, fun h => ⟨fun d => (h d).1, fun d => (h d).2⟩⟩

-- Under `Hyps`, `B x ≥ 0` for `x ≥ 0`, and `(B x)_d ≤ ∑_t B_{dt}` for `x` in the box.
private theorem Hyps.mulVec_nonneg (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) (d : ι) :
    0 ≤ (P.infectionMatrix *ᵥ x) d :=
  Finset.sum_nonneg fun t _ => mul_nonneg (h.infectionMatrix_nonneg d t) (hx t)

private theorem Hyps.mulVec_le (h : Hyps P) {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) (d : ι) :
    (P.infectionMatrix *ᵥ x) d ≤ ∑ t, P.infectionMatrix d t := by
  rw [mem_box_iff] at hx
  exact Finset.sum_le_sum fun t _ =>
    mul_le_of_le_one_right (h.infectionMatrix_nonneg d t) (hx t).2

-- Under `Hyps`, `f` maps the box into `x ≥ 0` (with no condition on the row sums of `B`).
private theorem Hyps.dbmfMap_nonneg (h : Hyps P) {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) :
    0 ≤ P.dbmfMap x := fun d => by
  have hB := h.mulVec_nonneg hx.1 d
  have h0 : 0 ≤ x d := hx.1 d
  have h1 : x d ≤ 1 := hx.2 d
  have := h.δ_le_one
  have : 0 ≤ (1 - x d) * (P.infectionMatrix *ᵥ x) d := mul_nonneg (by linarith) hB
  simp only [Pi.zero_apply, dbmfMap]
  nlinarith

-- Under `Hyps` and `β n (d_avg + d_max) / (n - 1) ≤ 1`, `f` maps the box into itself.
private theorem Hyps.mapsTo (h : Hyps P)
    (hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) :
    MapsTo P.dbmfMap (Icc (0 : ι → ℝ) 1) (Icc (0 : ι → ℝ) 1) := by
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hB0 := h.mulVec_nonneg hx0
  have hB1 := fun d => (h.mulVec_le hx d).trans (h.sum_infectionMatrix_le_one hrow d)
  rw [mem_box_iff] at hx ⊢
  intro d
  have := h.δ_pos
  have := h.δ_le_one
  obtain ⟨h0, h1⟩ := hx d
  constructor
  · simp only [dbmfMap]
    have : 0 ≤ (1 - x d) * (P.infectionMatrix *ᵥ x) d := mul_nonneg (by linarith) (hB0 d)
    nlinarith
  · simp only [dbmfMap]
    nlinarith [hB1 d, hB0 d]

/-! ### The map, the threshold matrix and irreducibility -/

-- `f(0) = 0`, and `f` is continuous (any parameters).
private theorem dbmfMap_zero : P.dbmfMap 0 = 0 := by
  funext d
  simp [dbmfMap]

private theorem continuous_dbmfMap : Continuous P.dbmfMap := by
  refine continuous_pi fun d => ?_
  have hB : Continuous fun x : ι → ℝ => (P.infectionMatrix *ᵥ x) d :=
    (continuous_apply d).comp (continuous_const.matrix_mulVec continuous_id)
  exact (continuous_const.mul (continuous_apply d)).add
    ((continuous_const.sub (continuous_apply d)).mul hB)

-- If every degree is `0`, then `B = 0` and `f(x) = (1 - δ) x` (any other parameters).
omit [Fintype ι] in
private theorem infectionMatrix_eq_zero_of_forall (h0 : ∀ d, P.deg d = 0) :
    P.infectionMatrix = 0 := by
  ext d t
  exact infectionMatrix_eq_zero (h0 d) (h0 t)

private theorem dbmfMap_of_forall (h0 : ∀ d, P.deg d = 0) (x : ι → ℝ) :
    P.dbmfMap x = (1 - P.δ) • x := by
  funext d
  simp [dbmfMap, infectionMatrix_eq_zero_of_forall h0]

variable [DecidableEq ι]

-- The entries of `F`, `F x = (1 - δ) x + B x`, and `f(x) = F x - x ∘ (B x)` (any parameters).
omit [Fintype ι] in
private theorem thresholdMatrix_apply (d t : ι) :
    P.thresholdMatrix d t = (if d = t then 1 - P.δ else 0) + P.infectionMatrix d t := by
  simp [thresholdMatrix, Matrix.one_apply]

private theorem thresholdMatrix_mulVec (x : ι → ℝ) :
    P.thresholdMatrix *ᵥ x = (1 - P.δ) • x + P.infectionMatrix *ᵥ x := by
  simp [thresholdMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]

-- `f(x) = F x - x ∘ (B x)` (any parameters).
private theorem dbmfMap_eq_sub (x : ι → ℝ) :
    P.dbmfMap x = P.thresholdMatrix *ᵥ x - fun d => x d * (P.infectionMatrix *ᵥ x) d := by
  funext d
  simp only [dbmfMap, thresholdMatrix_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

-- Under `Hyps`, `0 ≤ B ≤ F` entrywise.
private theorem Hyps.thresholdMatrix_nonneg (h : Hyps P) (d t : ι) :
    0 ≤ P.thresholdMatrix d t := by
  rw [thresholdMatrix_apply]
  have := h.infectionMatrix_nonneg d t
  split_ifs <;> linarith [h.δ_le_one]

private theorem Hyps.infectionMatrix_le_thresholdMatrix (h : Hyps P) (d t : ι) :
    P.infectionMatrix d t ≤ P.thresholdMatrix d t := by
  rw [thresholdMatrix_apply]
  split_ifs <;> linarith [h.δ_le_one]

-- Under `Hyps`, with a class `p` of positive degree, `F` is irreducible: `F_{dt} > 0` unless both
-- degrees are `0`, and then `(F²)_{dt} ≥ F_{dp} F_{pt} > 0`.
private theorem Hyps.isIrreducible (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p) :
    P.thresholdMatrix.IsIrreducible := by
  have hF : ∀ {d t : ι}, 1 ≤ P.deg d ∨ 1 ≤ P.deg t → 0 < P.thresholdMatrix d t := fun hdt =>
    (h.infectionMatrix_pos hdt).trans_le (h.infectionMatrix_le_thresholdMatrix _ _)
  refine (isIrreducible_iff_exists_pow_pos h.thresholdMatrix_nonneg).2 fun d t => ?_
  by_cases hdt : 1 ≤ P.deg d ∨ 1 ≤ P.deg t
  · exact ⟨1, one_pos, by rw [pow_one]; exact hF hdt⟩
  · refine ⟨2, two_pos, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    exact (mul_pos (hF (Or.inr hp)) (hF (Or.inl hp))).trans_le
      (Finset.single_le_sum (f := fun s => P.thresholdMatrix d s * P.thresholdMatrix s t)
        (fun s _ => mul_nonneg (h.thresholdMatrix_nonneg d s) (h.thresholdMatrix_nonneg s t))
        (Finset.mem_univ p))

/-! ### Perron–Frobenius vectors of `F` -/

-- Under `Hyps`, with a class of positive degree and `ρ(F) ≤ 1`: a positive left eigenvector `w`
-- of `F` for an eigenvalue `r ≤ 1`.
private theorem Hyps.exists_left_perron (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∃ r : ℝ, ∃ w : ι → ℝ, r ≤ 1 ∧ (∀ d, 0 < w d) ∧ P.thresholdMatrixᵀ *ᵥ w = r • w := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, w, hr, hw, hFw, -⟩ := (h.isIrreducible hp).transpose.perron_frobenius
  refine ⟨r, w, ?_, hw, hFw⟩
  have hle := le_spectralRadius_of_smul_le_mulVec (K := P.thresholdMatrixᵀ)
    (fun i j => h.thresholdMatrix_nonneg j i) (fun i => (hw i).le)
    (fun h0 => (hw p).ne' (by simp [h0])) hr.le hFw.ge
  rw [transpose_map, spectralRadius_transpose] at hle
  exact ENNReal.ofReal_le_one.1 (hle.trans hρ)

-- Under `Hyps`, with a class of positive degree and `ρ(F) > 1`: a positive right eigenvector `v`
-- of `F` for an eigenvalue `r > 1`, which is `ρ(F)` (`Matrix.spectralRadius_eq_of_perron`).
private theorem Hyps.exists_right_perron (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : 1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ))) :
    ∃ r : ℝ, ∃ v : ι → ℝ, 1 < r ∧ (∀ d, 0 < v d) ∧ P.thresholdMatrix *ᵥ v = r • v := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, v, hr, hv, hFv, hbound⟩ := (h.isIrreducible hp).perron_frobenius
  rw [Matrix.spectralRadius_eq_of_perron h.thresholdMatrix_nonneg hr hv hFv hbound] at hρ
  exact ⟨r, v, ENNReal.one_lt_ofReal.1 hρ, hv, hFv⟩

-- Under `Hyps`, for nonempty `ι` with every degree `0`: `F = (1 - δ) I` has row sums `1 - δ ≤ 1`,
-- so `ρ(F) ≤ 1`.
private theorem Hyps.spectralRadius_le_one_of_forall (h : Hyps P) [Nonempty ι]
    (h0 : ∀ d, P.deg d = 0) :
    spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 := by
  have hF : ∀ d t, P.thresholdMatrix d t = if d = t then 1 - P.δ else 0 := fun d t => by
    rw [thresholdMatrix_apply, infectionMatrix_eq_zero (h0 d) (h0 t), add_zero]
  refine MathlibExt.LinearAlgebra.Matrix.ShiftedResolvent.spectralRadius_le_one_of_rowSum_le_one
    h.thresholdMatrix_nonneg fun d => ?_
  simp only [hF, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  linarith [h.δ_pos]

/-! ### Below the threshold: a linear Lyapunov function -/

-- `w ⬝ f(x) = (Fᵀ w) ⬝ x - ∑_d w_d x_d (B x)_d` (any parameters).
private theorem dotProduct_dbmfMap (w x : ι → ℝ) :
    w ⬝ᵥ P.dbmfMap x =
      (P.thresholdMatrixᵀ *ᵥ w) ⬝ᵥ x - ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) := by
  rw [dbmfMap_eq_sub, dotProduct_sub, dotProduct_mulVec, mulVec_transpose]
  rfl

-- Under `Hyps`, `(B x)_d > 0` when `x ≥ 0`, `x_t > 0`, and `deg d ≥ 1` or `deg t ≥ 1`.
omit [DecidableEq ι] in
private theorem Hyps.mulVec_pos (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) {d t : ι}
    (hdt : 1 ≤ P.deg d ∨ 1 ≤ P.deg t) (ht : 0 < x t) : 0 < (P.infectionMatrix *ᵥ x) d :=
  (mul_pos (h.infectionMatrix_pos hdt) ht).trans_le
    (Finset.single_le_sum (f := fun s => P.infectionMatrix d s * x s)
      (fun s _ => mul_nonneg (h.infectionMatrix_nonneg d s) (hx s)) (Finset.mem_univ t))

-- `w ⬝ x > 0` when every `w_d > 0`, `x ≥ 0` and some `x_t > 0`.
omit [DecidableEq ι] in
private theorem dotProduct_pos_of_pos {w x : ι → ℝ} (hw : ∀ d, 0 < w d) (hx : 0 ≤ x) {t : ι}
    (ht : 0 < x t) : 0 < w ⬝ᵥ x :=
  (mul_pos (hw t) ht).trans_le (Finset.single_le_sum (f := fun d => w d * x d)
    (fun d _ => mul_nonneg (hw d).le (hx d)) (Finset.mem_univ t))

-- Under `Hyps`, for nonempty `ι` and `ρ(F) ≤ 1`: some `w > 0` has `w ⬝ f(x) ≤ w ⬝ x` for `x` in
-- the box and `w ⬝ f(f(x)) < w ⬝ x` for `x ≠ 0` in the box (with no condition on the row sums of
-- `B`, as `f` maps the box into `x ≥ 0`).
private theorem Hyps.exists_weight (h : Hyps P) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∃ w : ι → ℝ, (∀ d, 0 < w d) ∧
      (∀ x ∈ Icc (0 : ι → ℝ) 1, w ⬝ᵥ P.dbmfMap x ≤ w ⬝ᵥ x) ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 → w ⬝ᵥ P.dbmfMap (P.dbmfMap x) < w ⬝ᵥ x := by
  by_cases hp : ∃ p, 1 ≤ P.deg p
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨r, w, hr1, hw, hFw⟩ := h.exists_left_perron hp hρ
    have key : ∀ x, w ⬝ᵥ P.dbmfMap x =
        r * (w ⬝ᵥ x) - ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) := fun x => by
      rw [dotProduct_dbmfMap, hFw, smul_dotProduct, smul_eq_mul]
    have hφ : ∀ x : ι → ℝ, 0 ≤ x →
        0 ≤ ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) := fun x hx =>
      Finset.sum_nonneg fun d _ =>
        mul_nonneg (hw d).le (mul_nonneg (hx d) (h.mulVec_nonneg hx d))
    have hdec : ∀ x : ι → ℝ, 0 ≤ x → w ⬝ᵥ P.dbmfMap x ≤ w ⬝ᵥ x := fun x hx => by
      rw [key]
      nlinarith [hφ x hx, dotProduct_nonneg_of_nonneg (fun d => (hw d).le) hx]
    have hstr : ∀ x : ι → ℝ, 0 ≤ x → ∀ q, 1 ≤ P.deg q → 0 < x q →
        w ⬝ᵥ P.dbmfMap x < w ⬝ᵥ x := by
      intro x hx q hq hxq
      have hpos : 0 < ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) :=
        (mul_pos (hw q) (mul_pos hxq (h.mulVec_pos hx (Or.inl hq) hxq))).trans_le
          (Finset.single_le_sum (f := fun d => w d * (x d * (P.infectionMatrix *ᵥ x) d))
            (fun d _ => mul_nonneg (hw d).le (mul_nonneg (hx d) (h.mulVec_nonneg hx d)))
            (Finset.mem_univ q))
      rw [key]
      nlinarith [dotProduct_nonneg_of_nonneg (fun d => (hw d).le) hx]
    refine ⟨w, hw, fun x hx => hdec x hx.1, fun x hx hx0 => ?_⟩
    have hfx := h.dbmfMap_nonneg hx
    by_cases hq : ∃ q, 1 ≤ P.deg q ∧ 0 < x q
    · obtain ⟨q, hq, hxq⟩ := hq
      exact (hdec _ hfx).trans_lt (hstr x hx.1 q hq hxq)
    · push Not at hq
      obtain ⟨-, t, ht⟩ := Pi.lt_def.1 (lt_of_le_of_ne hx.1 (Ne.symm hx0))
      have hxp : x p = 0 := le_antisymm (hq p hp) (hx.1 p)
      have hfp : 0 < P.dbmfMap x p := by
        simp only [dbmfMap, hxp, mul_zero, sub_zero, one_mul, zero_add]
        exact h.mulVec_pos hx.1 (Or.inl hp) ht
      exact (hstr _ hfx p hp hfp).trans_le (hdec x hx.1)
  · push Not at hp
    have h0 : ∀ d, P.deg d = 0 := fun d => by have := hp d; omega
    have hδ := h.δ_pos
    have hδ1 := h.δ_le_one
    refine ⟨fun _ => 1, fun _ => one_pos, fun x hx => ?_, fun x hx hx0 => ?_⟩
    · rw [dbmfMap_of_forall h0, dotProduct_smul, smul_eq_mul]
      nlinarith [dotProduct_nonneg_of_nonneg (fun _ => zero_le_one) hx.1]
    · rw [dbmfMap_of_forall h0, dbmfMap_of_forall h0, smul_smul, dotProduct_smul, smul_eq_mul]
      obtain ⟨-, t, ht⟩ := Pi.lt_def.1 (lt_of_le_of_ne hx.1 (Ne.symm hx0))
      have hpos := dotProduct_pos_of_pos (fun _ => one_pos) hx.1 ht
      have : (1 - P.δ) * (1 - P.δ) < 1 := by nlinarith
      nlinarith

-- Discrete Lyapunov convergence: let `g` be continuous on a Hausdorff space and map a compact
-- set `K` into itself, and let `V` be continuous with `V (g y) ≤ V y` for `y ∈ K` and
-- `V (g (g y)) < V y` for `y ∈ K`, `y ≠ p`. Then every orbit of `g` from `K` tends to `p`.
omit [Fintype ι] [DecidableEq ι] in
private theorem tendsto_iterate_of_lyapunov {E : Type*} [TopologicalSpace E] [T2Space E]
    {K : Set E} (hK : IsCompact K) {g : E → E} (hg : Continuous g) (hgK : MapsTo g K K)
    {V : E → ℝ} (hV : Continuous V) {p : E} (hdec : ∀ y ∈ K, V (g y) ≤ V y)
    (hstrict : ∀ y ∈ K, y ≠ p → V (g (g y)) < V y) {x : E} (hx : x ∈ K) :
    Tendsto (fun k => g^[k] x) atTop (𝓝 p) := by
  have hu : ∀ k, g^[k] x ∈ K := fun k => hgK.iterate k hx
  have hanti : Antitone fun k => V (g^[k] x) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [Function.iterate_succ_apply']
    exact hdec _ (hu k)
  have hbdd : BddBelow (Set.range fun k => V (g^[k] x)) := by
    obtain ⟨b, hb⟩ := hK.bddBelow_image hV.continuousOn
    exact ⟨b, by rintro _ ⟨k, rfl⟩; exact hb ⟨_, hu k, rfl⟩⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hlim2 : Tendsto (fun k => V (g (g (g^[k] x)))) atTop (𝓝 (⨅ k, V (g^[k] x))) := by
    refine ((tendsto_add_atTop_iff_nat 2).2 hlim).congr fun k => ?_
    simp only [Function.iterate_succ_apply']
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu) fun y hyK hy => ?_
  by_contra hne
  have e1 : V y = ⨅ k, V (g^[k] x) :=
    eq_of_nhds_neBot ((hy.continuousAt_comp hV.continuousAt).clusterPt.mono hlim)
  have e2 : V (g (g y)) = ⨅ k, V (g^[k] x) :=
    eq_of_nhds_neBot
      ((hy.continuousAt_comp (hV.comp (hg.comp hg)).continuousAt).clusterPt.mono hlim2)
  exact (hstrict y hyK hne).ne (e2.trans e1.symm)

-- Under `Hyps`, `β n (d_avg + d_max) / (n - 1) ≤ 1`, for nonempty `ι` and `ρ(F) ≤ 1`: `0` is the
-- only equilibrium in the box, it is Lyapunov stable relative to the box, and it attracts every
-- orbit from the box.
private theorem Hyps.below (h : Hyps P)
    (hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    (∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0) ∧
    (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η → ∀ k, ‖P.dbmfMap^[k] x‖ < ε) ∧
    ∀ x ∈ Icc (0 : ι → ℝ) 1, Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 0) := by
  obtain ⟨w, hw, hdec, hstrict⟩ := h.exists_weight hρ
  refine ⟨fun x hx => ⟨fun hfx => ?_, fun hx0 => hx0 ▸ dbmfMap_zero⟩, fun ε hε => ?_,
    fun x hx => ?_⟩
  · by_contra hx0
    have := hstrict x hx hx0
    rw [hfx, hfx] at this
    exact lt_irrefl _ this
  · obtain ⟨d0, hd0⟩ := Finite.exists_min w
    have hc : 0 < w d0 := hw d0
    have hS : 0 < ∑ d, w d := Finset.sum_pos (fun d _ => hw d) Finset.univ_nonempty
    refine ⟨ε * w d0 / ∑ d, w d, by positivity, fun x hx hxη k => ?_⟩
    have hVk : ∀ j, w ⬝ᵥ P.dbmfMap^[j] x ≤ w ⬝ᵥ x := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact (hdec _ ((h.mapsTo hrow).iterate j hx)).trans ih
    have hk : P.dbmfMap^[k] x ∈ Icc (0 : ι → ℝ) 1 := (h.mapsTo hrow).iterate k hx
    have hnorm : ‖P.dbmfMap^[k] x‖ ≤ (w ⬝ᵥ P.dbmfMap^[k] x) / w d0 := by
      refine (pi_norm_le_iff_of_nonneg
        (div_nonneg (dotProduct_nonneg_of_nonneg (fun d => (hw d).le) hk.1) hc.le)).2 fun d => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hk.1 d), le_div_iff₀ hc]
      calc P.dbmfMap^[k] x d * w d0 ≤ w d * P.dbmfMap^[k] x d := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd0 d) (hk.1 d)
        _ ≤ w ⬝ᵥ P.dbmfMap^[k] x :=
            Finset.single_le_sum (f := fun d => w d * P.dbmfMap^[k] x d)
              (fun d _ => mul_nonneg (hw d).le (hk.1 d)) (Finset.mem_univ d)
    have hwx : w ⬝ᵥ x ≤ (∑ d, w d) * ‖x‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hw d).le
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x d))
    calc ‖P.dbmfMap^[k] x‖ ≤ (w ⬝ᵥ P.dbmfMap^[k] x) / w d0 := hnorm
      _ ≤ (∑ d, w d) * ‖x‖ / w d0 := by gcongr; exact (hVk k).trans hwx
      _ < (∑ d, w d) * (ε * w d0 / ∑ d, w d) / w d0 := by gcongr
      _ = ε := by field_simp
  · exact tendsto_iterate_of_lyapunov isCompact_Icc continuous_dbmfMap (h.mapsTo hrow)
      (continuous_const.dotProduct continuous_id) hdec hstrict hx

/-! ### Below the threshold with no condition on the row sums -/

-- Under `Hyps`, for nonempty `ι` and `ρ(F) ≤ 1`, the only fixed point `x ≥ 0` of `f` is `0`: for a
-- positive left eigenvector `w` of `F` for an eigenvalue `r ≤ 1`, a fixed point has
-- `∑_d w_d x_d (B x)_d = (r - 1) (w ⬝ x) ≤ 0`, so `x_d (B x)_d = 0` and `δ x_d² = 0`.
private theorem Hyps.eq_zero_of_fixed (h : Hyps P) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) {x : ι → ℝ}
    (hx : 0 ≤ x) (hfx : P.dbmfMap x = x) : x = 0 := by
  have hfe : ∀ d, P.δ * x d = (1 - x d) * (P.infectionMatrix *ᵥ x) d := fun d => by
    have := congrFun hfx d
    simp only [dbmfMap] at this
    linarith
  have hδ := h.δ_pos
  by_cases hp : ∃ p, 1 ≤ P.deg p
  · obtain ⟨p, hp⟩ := hp
    obtain ⟨r, w, hr1, hw, hFw⟩ := h.exists_left_perron hp hρ
    have key := dotProduct_dbmfMap (P := P) w x
    rw [hfx, hFw, smul_dotProduct, smul_eq_mul] at key
    have hterm : ∀ d, 0 ≤ w d * (x d * (P.infectionMatrix *ᵥ x) d) := fun d =>
      mul_nonneg (hw d).le (mul_nonneg (hx d) (h.mulVec_nonneg hx d))
    have hwx := dotProduct_nonneg_of_nonneg (fun d => (hw d).le) hx
    have hsum : ∑ d, w d * (x d * (P.infectionMatrix *ᵥ x) d) = 0 :=
      le_antisymm (by nlinarith) (Finset.sum_nonneg fun d _ => hterm d)
    funext d
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hterm d).1 hsum d (Finset.mem_univ d)
    have hxB : x d * (P.infectionMatrix *ᵥ x) d = 0 := (mul_eq_zero.1 h0).resolve_left (hw d).ne'
    have hsq : P.δ * x d * x d = 0 := by
      rw [hfe d]
      linear_combination (1 - x d) * hxB
    rcases mul_eq_zero.1 hsq with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_left hδ.ne'
    · exact h1
  · push Not at hp
    have h0 : ∀ d, P.deg d = 0 := fun d => by have := hp d; omega
    funext d
    have h1 := congrFun ((dbmfMap_of_forall h0 x).symm.trans hfx) d
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : P.δ * x d = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_left hδ.ne'

-- Under `Hyps`, for nonempty `ι` and `ρ(F) ≤ 1`, `0` is Lyapunov stable relative to the box: with
-- `w` as in `exists_weight`, the states `x` of the box with `w ⬝ x < min_d w_d` stay there, as `f`
-- maps the box into `x ≥ 0` and `w ⬝ f(x) ≤ w ⬝ x`.
private theorem Hyps.stable_zero (h : Hyps P) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η → ∀ k, ‖P.dbmfMap^[k] x‖ < ε := by
  obtain ⟨w, hw, hdec, -⟩ := h.exists_weight hρ
  intro ε hε
  obtain ⟨d0, hd0⟩ := Finite.exists_min w
  have hc : 0 < w d0 := hw d0
  have hS : 0 < ∑ d, w d := Finset.sum_pos (fun d _ => hw d) Finset.univ_nonempty
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have hnorm : ∀ y : ι → ℝ, 0 ≤ y → ‖y‖ ≤ (w ⬝ᵥ y) / w d0 := fun y hy => by
    refine (pi_norm_le_iff_of_nonneg
      (div_nonneg (dotProduct_nonneg_of_nonneg (fun d => (hw d).le) hy) hc.le)).2 fun d => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hy d), le_div_iff₀ hc]
    calc y d * w d0 ≤ w d * y d := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd0 d) (hy d)
      _ ≤ w ⬝ᵥ y := Finset.single_le_sum (f := fun d => w d * y d)
            (fun d _ => mul_nonneg (hw d).le (hy d)) (Finset.mem_univ d)
  refine ⟨min ε 1 * w d0 / ∑ d, w d, by positivity, fun x hx hxη => ?_⟩
  have hwx : w ⬝ᵥ x ≤ (∑ d, w d) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hw d).le
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x d))
  have hwx' : w ⬝ᵥ x / w d0 < min ε 1 := by
    rw [div_lt_iff₀ hc]
    calc w ⬝ᵥ x ≤ (∑ d, w d) * ‖x‖ := hwx
      _ < (∑ d, w d) * (min ε 1 * w d0 / ∑ d, w d) := by gcongr
      _ = min ε 1 * w d0 := by field_simp
  -- the orbit stays in the box, with `w ⬝ f^[k] x ≤ w ⬝ x`
  have key : ∀ k, P.dbmfMap^[k] x ∈ Icc (0 : ι → ℝ) 1 ∧ w ⬝ᵥ P.dbmfMap^[k] x ≤ w ⬝ᵥ x := by
    intro k
    induction k with
    | zero => exact ⟨hx, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hf0 := h.dbmfMap_nonneg ih.1
      have hle : w ⬝ᵥ P.dbmfMap (P.dbmfMap^[k] x) ≤ w ⬝ᵥ x := (hdec _ ih.1).trans ih.2
      refine ⟨⟨hf0, fun d => ?_⟩, hle⟩
      have h1 : ‖P.dbmfMap (P.dbmfMap^[k] x)‖ < 1 :=
        ((hnorm _ hf0).trans (div_le_div_of_nonneg_right hle hc.le)).trans_lt
          (hwx'.trans_le (min_le_right _ _))
      have h2 := (le_abs_self _).trans
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (P.dbmfMap (P.dbmfMap^[k] x)) d))
      exact h2.trans h1.le
  intro k
  calc ‖P.dbmfMap^[k] x‖ ≤ (w ⬝ᵥ P.dbmfMap^[k] x) / w d0 := hnorm _ (key k).1.1
    _ ≤ (w ⬝ᵥ x) / w d0 := div_le_div_of_nonneg_right (key k).2 hc.le
    _ < min ε 1 := hwx'
    _ ≤ ε := min_le_left _ _


-- Under `Hyps`, with a class of positive degree and `ρ(F) ≤ 1`: a positive right eigenvector `v`
-- of `F` for an eigenvalue `r ≤ 1`.
private theorem Hyps.exists_right_perron_le (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∃ r : ℝ, ∃ v : ι → ℝ, r ≤ 1 ∧ (∀ d, 0 < v d) ∧ P.thresholdMatrix *ᵥ v = r • v := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, v, hr, hv, hFv, -⟩ := (h.isIrreducible hp).perron_frobenius
  refine ⟨r, v, ?_, hv, hFv⟩
  have hle := le_spectralRadius_of_smul_le_mulVec (K := P.thresholdMatrix)
    h.thresholdMatrix_nonneg (fun i => (hv i).le)
    (fun h0 => (hv p).ne' (by simp [h0])) hr.le hFv.ge
  exact ENNReal.ofReal_le_one.1 (hle.trans hρ)

-- Under `Hyps`, for nonempty `ι` and `ρ(F) ≤ 1`, `0` attracts the orbits from the states of the box
-- near it: for `v > 0` with `F v ≤ v` (a right Perron vector of `F`, or `1` if every degree is `0`)
-- and `c = 1 / max_d v_d`, the order interval `[0, c v]` lies in the box, and `f` maps it into
-- itself, as `0 ≤ f(x) ≤ F x ≤ F (c v) ≤ c v` there; on this compact set `V(x) = w ⬝ x`, with `w`
-- as in `exists_weight`, does not increase and decreases strictly in two steps away from `0`.
private theorem Hyps.attracts_zero (h : Hyps P) [Nonempty ι]
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η →
      Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 0) := by
  obtain ⟨w, hw, hdec, hstrict⟩ := h.exists_weight hρ
  obtain ⟨v, hv, hFv⟩ : ∃ v : ι → ℝ, (∀ d, 0 < v d) ∧ P.thresholdMatrix *ᵥ v ≤ v := by
    by_cases hp : ∃ p, 1 ≤ P.deg p
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨r, v, hr1, hv, hFv⟩ := h.exists_right_perron_le hp hρ
      refine ⟨v, hv, fun d => ?_⟩
      rw [hFv, Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left (hv d).le hr1
    · push Not at hp
      have h0 : ∀ d, P.deg d = 0 := fun d => by have := hp d; omega
      refine ⟨fun _ => 1, fun _ => one_pos, fun d => ?_⟩
      have := congrFun (thresholdMatrix_mulVec (P := P) fun _ => 1) d
      rw [infectionMatrix_eq_zero_of_forall h0, Matrix.zero_mulVec] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one,
        add_zero] at this
      rw [this]
      linarith [h.δ_pos]
  obtain ⟨dM, hdM⟩ := Finite.exists_max v
  obtain ⟨dm, hdm⟩ := Finite.exists_min v
  have hvM := hv dM
  set c := 1 / v dM with hc_def
  have hc : 0 < c := one_div_pos.2 hvM
  have hcv : ∀ d, c * v d ≤ 1 := fun d => by
    rw [hc_def, one_div, inv_mul_le_iff₀ hvM, mul_one]
    exact hdM d
  have hKbox : Icc (0 : ι → ℝ) (c • v) ⊆ Icc 0 1 := fun x hx =>
    ⟨hx.1, fun d => (hx.2 d).trans
      (by simpa only [Pi.smul_apply, smul_eq_mul, Pi.one_apply] using hcv d)⟩
  have hK : MapsTo P.dbmfMap (Icc (0 : ι → ℝ) (c • v)) (Icc 0 (c • v)) := by
    intro x hx
    have hxbox := hKbox hx
    refine ⟨h.dbmfMap_nonneg hxbox, fun d => ?_⟩
    have h1 : P.dbmfMap x d ≤ (P.thresholdMatrix *ᵥ x) d := by
      rw [dbmfMap_eq_sub, Pi.sub_apply]
      linarith [mul_nonneg (hx.1 d) (h.mulVec_nonneg hx.1 d)]
    have h2 : (P.thresholdMatrix *ᵥ x) d ≤ (P.thresholdMatrix *ᵥ (c • v)) d :=
      Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hx.2 t) (h.thresholdMatrix_nonneg d t)
    have h3 : (P.thresholdMatrix *ᵥ (c • v)) d ≤ (c • v) d := by
      rw [mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hFv d) hc.le
    exact h1.trans (h2.trans h3)
  refine ⟨c * v dm, mul_pos hc (hv dm), fun x hx hxη => ?_⟩
  have hxK : x ∈ Icc (0 : ι → ℝ) (c • v) := by
    refine ⟨hx.1, fun d => ?_⟩
    have h1 : x d ≤ ‖x‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x d))
    have h2 : c * v dm ≤ c * v d := mul_le_mul_of_nonneg_left (hdm d) hc.le
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact tendsto_iterate_of_lyapunov isCompact_Icc continuous_dbmfMap hK
    (continuous_const.dotProduct continuous_id) (fun y hy => hdec y (hKbox hy))
    (fun y hy hy0 => hstrict y (hKbox hy) hy0) hxK

/-! ### Above the threshold: the endemic equilibrium -/

-- Under `Hyps`, `x ≤ y` gives `B x ≤ B y`.
omit [DecidableEq ι] in
private theorem Hyps.mulVec_mono (h : Hyps P) {x y : ι → ℝ} (hxy : x ≤ y) (d : ι) :
    (P.infectionMatrix *ᵥ x) d ≤ (P.infectionMatrix *ᵥ y) d :=
  Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hxy t) (h.infectionMatrix_nonneg d t)

-- The map `g(x)_d = (B x)_d / (δ + (B x)_d)` (any parameters).
private noncomputable def fixMap (x : ι → ℝ) : ι → ℝ := fun d =>
  (P.infectionMatrix *ᵥ x) d / (P.δ + (P.infectionMatrix *ᵥ x) d)

-- Under `Hyps`, for `x ≥ 0`: `0 ≤ g(x) < 1`, `g` is monotone from `x` and continuous at `x`, and
-- `f x = x ↔ g x = x`.
omit [DecidableEq ι] in
private theorem Hyps.fixMap_nonneg (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) : 0 ≤ P.fixMap x :=
  fun d => div_nonneg (h.mulVec_nonneg hx d) (by linarith [h.mulVec_nonneg hx d, h.δ_pos])

omit [DecidableEq ι] in
private theorem Hyps.fixMap_lt_one (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) (d : ι) :
    P.fixMap x d < 1 :=
  (div_lt_one (by linarith [h.mulVec_nonneg hx d, h.δ_pos])).2 (by linarith [h.δ_pos])

omit [DecidableEq ι] in
private theorem Hyps.fixMap_mono (h : Hyps P) {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    P.fixMap x ≤ P.fixMap y := by
  intro d
  have hBx := h.mulVec_nonneg hx d
  have hBxy := h.mulVec_mono hxy d
  have hδ := h.δ_pos
  simp only [fixMap]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

omit [DecidableEq ι] in
private theorem Hyps.continuousAt_fixMap (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) :
    ContinuousAt P.fixMap x := by
  refine continuousAt_pi.2 fun d => ?_
  have hB : Continuous fun y : ι → ℝ => (P.infectionMatrix *ᵥ y) d :=
    (continuous_apply d).comp (continuous_const.matrix_mulVec continuous_id)
  exact hB.continuousAt.div (continuous_const.add hB).continuousAt
    (by linarith [h.mulVec_nonneg hx d, h.δ_pos])

omit [DecidableEq ι] in
private theorem Hyps.dbmfMap_eq_self_iff (h : Hyps P) {x : ι → ℝ} (hx : 0 ≤ x) :
    P.dbmfMap x = x ↔ P.fixMap x = x := by
  have hden : ∀ d, 0 < P.δ + (P.infectionMatrix *ᵥ x) d := fun d => by
    linarith [h.mulVec_nonneg hx d, h.δ_pos]
  constructor
  · intro hf
    funext d
    have := congrFun hf d
    simp only [dbmfMap] at this
    simp only [fixMap]
    rw [div_eq_iff (hden d).ne']
    linarith
  · intro hg
    funext d
    have := congrFun hg d
    simp only [fixMap] at this
    rw [div_eq_iff (hden d).ne'] at this
    simp only [dbmfMap]
    linarith

-- Under `Hyps`, with a class of positive degree and `ρ(F) > 1`: `f` has a fixed point in
-- `(0, 1)^ι`, the increasing limit of the iterates of `g` from `ε v` for a positive Perron
-- vector `v` of `F` and a small `ε > 0`.
private theorem Hyps.exists_endemic (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : 1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ))) :
    ∃ xs : ι → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧ P.dbmfMap xs = xs := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, v, hr, hv, hFv⟩ := h.exists_right_perron hp hρ
  have hδ := h.δ_pos
  have hBv : ∀ d, (P.infectionMatrix *ᵥ v) d = (r - 1 + P.δ) * v d := fun d => by
    have := congrFun hFv d
    rw [thresholdMatrix_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  set a := r - 1 + P.δ with ha_def
  have ha : P.δ < a := by linarith
  have hM : 0 < ∑ d, v d := Finset.sum_pos (fun d _ => hv d) Finset.univ_nonempty
  have hvM : ∀ d, v d ≤ ∑ d, v d := fun d =>
    Finset.single_le_sum (f := v) (fun d _ => (hv d).le) (Finset.mem_univ d)
  set ε := (a - P.δ) / (a * ∑ d, v d) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (mul_pos (by linarith) hM)
  have hεv : ∀ d, a * (ε * v d) ≤ a - P.δ := fun d => by
    have : a * (ε * (∑ d, v d)) = a - P.δ := by
      have : a ≠ 0 := by linarith
      rw [hε_def]; field_simp
    nlinarith [hvM d, mul_pos (by linarith : (0 : ℝ) < a) hε]
  have hy0 : (0 : ι → ℝ) ≤ ε • v := fun d => by
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; exact (mul_pos hε (hv d)).le
  have hsub : ε • v ≤ P.fixMap (ε • v) := by
    intro d
    have hB : (P.infectionMatrix *ᵥ (ε • v)) d = a * (ε * v d) := by
      rw [mulVec_smul, Pi.smul_apply, hBv, smul_eq_mul]; ring
    simp only [fixMap, hB, Pi.smul_apply, smul_eq_mul]
    have hpos : 0 < ε * v d := mul_pos hε (hv d)
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith [hεv d]
  set u : ℕ → ι → ℝ := fun k => P.fixMap^[k] (ε • v) with hu_def
  have hu_succ : ∀ k, u (k + 1) = P.fixMap (u k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k
    induction k with
    | zero => exact hy0
    | succ k ih => rw [hu_succ]; exact h.fixMap_nonneg ih
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k with
    | zero => rw [hu_succ]; exact hsub
    | succ k ih =>
      calc u (k + 1) = P.fixMap (u k) := hu_succ k
        _ ≤ P.fixMap (u (k + 1)) := h.fixMap_mono (hu_nonneg k) ih
        _ = u (k + 1 + 1) := (hu_succ (k + 1)).symm
  have hbdd : BddAbove (Set.range u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero =>
      intro d
      have := hεv d
      simp only [hu_def, Function.iterate_zero, id, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      nlinarith
    | succ k =>
      rw [hu_succ]
      exact fun d => (h.fixMap_lt_one (hu_nonneg k) d).le
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hxs0 : ε • v ≤ ⨆ k, u k := le_ciSup hbdd 0
  have hxs_nonneg : 0 ≤ ⨆ k, u k := hy0.trans hxs0
  have hfix : P.fixMap (⨆ k, u k) = ⨆ k, u k :=
    isFixedPt_of_tendsto_iterate hlim (h.continuousAt_fixMap hxs_nonneg)
  refine ⟨⨆ k, u k, fun d => ⟨?_, ?_⟩, (h.dbmfMap_eq_self_iff hxs_nonneg).2 hfix⟩
  · exact (mul_pos hε (hv d)).trans_le (hxs0 d)
  · rw [← hfix]
    exact h.fixMap_lt_one hxs_nonneg d

-- Under `Hyps`, with a class of positive degree: a nonzero fixed point `z` of `f` in the box has
-- `z > 0` and `B z > 0`.
omit [DecidableEq ι] in
private theorem Hyps.pos_of_fixed (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p) {z : ι → ℝ}
    (hz : z ∈ Icc (0 : ι → ℝ) 1) (hfz : P.dbmfMap z = z) (hz0 : z ≠ 0) :
    (∀ d, 0 < z d) ∧ ∀ d, 0 < (P.infectionMatrix *ᵥ z) d := by
  have hfe : ∀ d, P.δ * z d = (1 - z d) * (P.infectionMatrix *ᵥ z) d := fun d => by
    have := congrFun hfz d
    simp only [dbmfMap] at this
    linarith
  have hq : ∃ q, 1 ≤ P.deg q ∧ 0 < z q := by
    obtain ⟨-, t, ht⟩ := Pi.lt_def.1 (lt_of_le_of_ne hz.1 (Ne.symm hz0))
    by_cases htd : 1 ≤ P.deg t
    · exact ⟨t, htd, ht⟩
    · refine ⟨p, hp, lt_of_le_of_ne (hz.1 p) fun hzp => ?_⟩
      have := hfe p
      rw [← hzp] at this
      linarith [h.mulVec_pos hz.1 (Or.inl hp) ht]
  obtain ⟨q, hq, hzq⟩ := hq
  have hB : ∀ d, 0 < (P.infectionMatrix *ᵥ z) d := fun d => h.mulVec_pos hz.1 (Or.inr hq) hzq
  refine ⟨fun d => lt_of_le_of_ne (hz.1 d) fun hzd => ?_, hB⟩
  have := hfe d
  rw [← hzd] at this
  linarith [hB d]

-- Under `Hyps`, for nonempty `ι`: if `z > 0` and `z' > 0` are fixed points of `g` and `B z' > 0`,
-- then `z' ≤ z`, as `g(c z') > c g(z')` for `0 < c < 1`.
omit [DecidableEq ι] in
private theorem Hyps.le_of_fixMap (h : Hyps P) [Nonempty ι] {z z' : ι → ℝ}
    (hz : ∀ d, 0 < z d) (hz' : ∀ d, 0 < z' d) (hgz : P.fixMap z = z)
    (hgz' : P.fixMap z' = z') (hBz' : ∀ d, 0 < (P.infectionMatrix *ᵥ z') d) : z' ≤ z := by
  obtain ⟨d0, hd0⟩ := Finite.exists_min fun d => z d / z' d
  set c := z d0 / z' d0 with hc_def
  have hc : 0 < c := div_pos (hz d0) (hz' d0)
  have hcz : c • z' ≤ z := fun d => by
    have : c ≤ z d / z' d := hd0 d
    rw [le_div_iff₀ (hz' d)] at this
    simpa [smul_eq_mul] using this
  have hcd0 : c * z' d0 = z d0 := by rw [hc_def]; field_simp [(hz' d0).ne']
  by_cases hc1 : 1 ≤ c
  · intro d
    have := hcz d
    simp only [Pi.smul_apply, smul_eq_mul] at this
    nlinarith [hz' d]
  · push Not at hc1
    exfalso
    have hmono := h.fixMap_mono (fun d => by
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; exact (mul_pos hc (hz' d)).le) hcz d0
    rw [hgz] at hmono
    set s := (P.infectionMatrix *ᵥ z') d0 with hs_def
    have hs : 0 < s := hBz' d0
    have hδ := h.δ_pos
    have hz'd0 : z' d0 = s / (P.δ + s) := by
      have := congrFun hgz' d0
      simp only [fixMap] at this
      rw [← hs_def] at this
      exact this.symm
    have hg : P.fixMap (c • z') d0 = c * s / (P.δ + c * s) := by
      simp only [fixMap, mulVec_smul, Pi.smul_apply, smul_eq_mul, hs_def]
    have hlt : c * z' d0 < P.fixMap (c • z') d0 := by
      rw [hg, hz'd0, mul_div_assoc']
      exact div_lt_div_of_pos_left (mul_pos hc hs) (by positivity) (by nlinarith)
    linarith

-- Under `Hyps`, with a class of positive degree and `ρ(F) > 1`: the equilibria in the box are
-- exactly `0` and one `xs` with `0 < xs < 1`.
private theorem Hyps.above (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hρ : 1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ))) :
    ∃ xs : ι → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧
      ∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨xs, hxs, hfxs⟩ := h.exists_endemic hp hρ
  have hxs0 : 0 ≤ xs := fun d => (hxs d).1.le
  have hxs_box : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨hxs0, fun d => (hxs d).2.le⟩
  have hxs_ne : xs ≠ 0 := fun h0 => (hxs p).1.ne' (by rw [h0]; rfl)
  refine ⟨xs, hxs, fun x hx => ⟨fun hfx => ?_, ?_⟩⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      obtain ⟨hxpos, hBx⟩ := h.pos_of_fixed hp hx hfx hx0
      obtain ⟨-, hBxs⟩ := h.pos_of_fixed hp hxs_box hfxs hxs_ne
      have hgx := (h.dbmfMap_eq_self_iff hx.1).1 hfx
      have hgxs := (h.dbmfMap_eq_self_iff hxs0).1 hfxs
      exact le_antisymm (h.le_of_fixMap (fun d => (hxs d).1) hxpos hgxs hgx hBx)
        (h.le_of_fixMap hxpos (fun d => (hxs d).1) hgx hgxs hBxs)
  · rintro (rfl | rfl)
    · exact dbmfMap_zero
    · exact hfxs

-- Under `Hyps`, a fixed point `xs ≠ 0` of `f` gives a class of positive degree, as otherwise
-- `f(x) = (1 - δ) x`.
omit [DecidableEq ι] in
private theorem Hyps.exists_deg_pos_of_fixed (h : Hyps P) {xs : ι → ℝ} (hxs0 : xs ≠ 0)
    (hfxs : P.dbmfMap xs = xs) : ∃ p, 1 ≤ P.deg p := by
  by_contra hc
  push Not at hc
  have h0 : ∀ d, P.deg d = 0 := fun d => by have := hc d; omega
  refine hxs0 (funext fun d => ?_)
  have h1 := congrFun ((dbmfMap_of_forall h0 xs).symm.trans hfxs) d
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 : P.δ * xs d = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left h.δ_pos.ne'

-- Under `Hyps`, a fixed point `xs ≠ 0` of `f` in the box has `0 < xs < 1`, and the fixed points of
-- `f` in the box are exactly `0` and `xs`.
omit [DecidableEq ι] in
private theorem Hyps.endemic_of_fixed (h : Hyps P) {xs : ι → ℝ}
    (hxs : xs ∈ Icc (0 : ι → ℝ) 1) (hxs0 : xs ≠ 0) (hfxs : P.dbmfMap xs = xs) :
    (∀ d, 0 < xs d ∧ xs d < 1) ∧ ∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs := by
  obtain ⟨p, hp⟩ := h.exists_deg_pos_of_fixed hxs0 hfxs
  have : Nonempty ι := ⟨p⟩
  obtain ⟨hpos, hBxs⟩ := h.pos_of_fixed hp hxs hfxs hxs0
  have hgxs := (h.dbmfMap_eq_self_iff hxs.1).1 hfxs
  refine ⟨fun d => ⟨hpos d, ?_⟩, fun x hx => ⟨fun hfx => ?_, ?_⟩⟩
  · rw [← hgxs]
    exact h.fixMap_lt_one hxs.1 d
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      obtain ⟨hxpos, hBx⟩ := h.pos_of_fixed hp hx hfx hx0
      have hgx := (h.dbmfMap_eq_self_iff hx.1).1 hfx
      exact le_antisymm (h.le_of_fixMap hpos hxpos hgxs hgx hBx)
        (h.le_of_fixMap hxpos hpos hgx hgxs hBxs)
  · rintro (rfl | rfl)
    · exact dbmfMap_zero
    · exact hfxs

/-! ### Above the threshold: local stability of the endemic equilibrium -/

-- Under `Hyps`, `δ + β (d_avg + d_max) ≤ 1`, a class `p` of positive degree and `xs` with
-- `0 < xs < 1`: `0 < (B xs)_d < 2 (1 - δ)` for every class, as `(B xs)_d` is less than the row
-- sum of `B`, at most `β n (d_avg + d_max) / (n - 1) ≤ 2 β (d_avg + d_max)`, since `n ≥ 2`.
omit [DecidableEq ι] in
private theorem Hyps.endemic_load_lt (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hH2 : P.δ + P.β * (P.avgDegree + P.maxDegree) ≤ 1) {xs : ι → ℝ}
    (hxs : ∀ d, 0 < xs d ∧ xs d < 1) (d : ι) :
    0 < (P.infectionMatrix *ᵥ xs) d ∧ (P.infectionMatrix *ᵥ xs) d < 2 * (1 - P.δ) := by
  have hxs0 : 0 ≤ xs := fun t => (hxs t).1.le
  refine ⟨h.mulVec_pos hxs0 (Or.inr hp) (hxs p).1, ?_⟩
  have hlt : (P.infectionMatrix *ᵥ xs) d < ∑ t, P.infectionMatrix d t := by
    rw [show (P.infectionMatrix *ᵥ xs) d = ∑ t, P.infectionMatrix d t * xs t from rfl]
    refine Finset.sum_lt_sum (fun t _ =>
      mul_le_of_le_one_right (h.infectionMatrix_nonneg d t) (hxs t).2.le) ⟨p, Finset.mem_univ p, ?_⟩
    exact mul_lt_of_lt_one_right (h.infectionMatrix_pos (Or.inr hp)) (hxs p).2
  have hn : (2 : ℝ) ≤ P.n := by
    have h1 : (1 : ℝ) ≤ P.deg p := by exact_mod_cast hp
    have h2 : (P.deg p : ℝ) + 1 ≤ P.n := by exact_mod_cast h.deg_lt p
    linarith
  have hY : 0 ≤ P.avgDegree + P.maxDegree :=
    add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (h.m_pos t).le (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hβY : 0 ≤ P.β * (P.avgDegree + P.maxDegree) := mul_nonneg h.β_pos.le hY
  have hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤
      2 * (P.β * (P.avgDegree + P.maxDegree)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hβY (sub_nonneg.2 hn)]
  linarith [h.sum_infectionMatrix_le d]

-- Under `Hyps`, for `xs` with `0 < xs < 1` and `f xs = xs`, `S = B xs`, `s ≥ 0` and `x` with
-- `|x_t - xs_t| ≤ s xs_t` for every class: `|f(x)_d - xs_d| ≤ s xs_d (|1 - δ - S_d| + δ + s S_d)`,
-- as `f(x) - xs = (1 - δ - S) ∘ e + (1 - xs) ∘ (B e) - e ∘ (B e)` for `e = x - xs`,
-- `|(B e)_d| ≤ s S_d`, and `(1 - xs_d) S_d = δ xs_d`.
omit [DecidableEq ι] in
private theorem Hyps.dbmfMap_sub_le (h : Hyps P) {xs : ι → ℝ} (hxs : ∀ d, 0 < xs d ∧ xs d < 1)
    (hfxs : P.dbmfMap xs = xs) {s : ℝ} (hs : 0 ≤ s) {x : ι → ℝ}
    (hx : ∀ t, |x t - xs t| ≤ s * xs t) (d : ι) :
    |P.dbmfMap x d - xs d| ≤ s * xs d *
      (|1 - P.δ - (P.infectionMatrix *ᵥ xs) d| + P.δ + s * (P.infectionMatrix *ᵥ xs) d) := by
  set S := (P.infectionMatrix *ᵥ xs) d with hS
  set E := (P.infectionMatrix *ᵥ (x - xs)) d with hE
  have hfe : P.δ * xs d = (1 - xs d) * S := by
    have := congrFun hfxs d
    simp only [dbmfMap] at this
    rw [hS]
    linarith
  have hBx : (P.infectionMatrix *ᵥ x) d = S + E := by
    simp only [hS, hE, mulVec, dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hEle : |E| ≤ s * S := by
    calc |E| ≤ ∑ t, |P.infectionMatrix d t * (x - xs) t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t, P.infectionMatrix d t * (s * xs t) := Finset.sum_le_sum fun t _ => by
          rw [abs_mul, abs_of_nonneg (h.infectionMatrix_nonneg d t), Pi.sub_apply]
          exact mul_le_mul_of_nonneg_left (hx t) (h.infectionMatrix_nonneg d t)
      _ = s * S := by
          rw [hS, show (P.infectionMatrix *ᵥ xs) d = ∑ t, P.infectionMatrix d t * xs t from rfl,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
  have hid : P.dbmfMap x d - xs d =
      (1 - P.δ - S) * (x d - xs d) + (1 - xs d) * E - (x d - xs d) * E := by
    simp only [dbmfMap]
    rw [hBx]
    linear_combination -hfe
  have h1x : 0 ≤ 1 - xs d := by linarith [(hxs d).2]
  have he := hx d
  have b1 : |1 - P.δ - S| * |x d - xs d| ≤ |1 - P.δ - S| * (s * xs d) :=
    mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have b2 : (1 - xs d) * |E| ≤ (1 - xs d) * (s * S) := mul_le_mul_of_nonneg_left hEle h1x
  have b3 : |x d - xs d| * |E| ≤ (s * xs d) * (s * S) :=
    mul_le_mul he hEle (abs_nonneg _) (mul_nonneg hs (hxs d).1.le)
  have habs : |P.dbmfMap x d - xs d| ≤
      |1 - P.δ - S| * |x d - xs d| + (1 - xs d) * |E| + |x d - xs d| * |E| := by
    rw [hid]
    have a1 := abs_mul (1 - P.δ - S) (x d - xs d)
    have a2 : |(1 - xs d) * E| = (1 - xs d) * |E| := by rw [abs_mul, abs_of_nonneg h1x]
    have a3 := abs_mul (x d - xs d) E
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [neg_abs_le ((1 - P.δ - S) * (x d - xs d)), neg_abs_le ((1 - xs d) * E),
        le_abs_self ((x d - xs d) * E)]
    · linarith [le_abs_self ((1 - P.δ - S) * (x d - xs d)), le_abs_self ((1 - xs d) * E),
        neg_abs_le ((x d - xs d) * E)]
  calc |P.dbmfMap x d - xs d|
      ≤ |1 - P.δ - S| * (s * xs d) + (1 - xs d) * (s * S) + (s * xs d) * (s * S) := by
        linarith
    _ = s * xs d * (|1 - P.δ - S| + P.δ + s * S) := by linear_combination (-s) * hfe

-- Under `Hyps`, `δ + β (d_avg + d_max) ≤ 1`, a class `p` of positive degree and a fixed point `xs`
-- with `0 < xs < 1`: there are `r > 0` and `0 ≤ q < 1` such that `|x_t - xs_t| ≤ s xs_t` for every
-- class, with `0 ≤ s ≤ r`, gives `|f^[k](x)_t - xs_t| ≤ q^k s xs_t` for every `k` and class. Here
-- `q = κ + r max_d S_d` with `κ = max_d (|1 - δ - S_d| + δ) < 1`, as `0 < S_d < 2 (1 - δ)`.
omit [DecidableEq ι] in
private theorem Hyps.endemic_contraction (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hH2 : P.δ + P.β * (P.avgDegree + P.maxDegree) ≤ 1) {xs : ι → ℝ}
    (hxs : ∀ d, 0 < xs d ∧ xs d < 1) (hfxs : P.dbmfMap xs = xs) :
    ∃ r > 0, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ s, 0 ≤ s → s ≤ r → ∀ x : ι → ℝ,
      (∀ t, |x t - xs t| ≤ s * xs t) → ∀ k t, |P.dbmfMap^[k] x t - xs t| ≤ q ^ k * s * xs t := by
  have : Nonempty ι := ⟨p⟩
  have hload := h.endemic_load_lt hp hH2 hxs
  set S := P.infectionMatrix *ᵥ xs with hS
  set κd : ι → ℝ := fun d => |1 - P.δ - S d| + P.δ with hκd
  have hκd1 : ∀ d, κd d < 1 := fun d => by
    obtain ⟨h0, h2⟩ := hload d
    simp only [hκd]
    rcases le_or_gt 0 (1 - P.δ - S d) with hc | hc
    · rw [abs_of_nonneg hc]
      linarith
    · rw [abs_of_neg hc]
      linarith
  have hκd0 : ∀ d, 0 ≤ κd d := fun d => add_nonneg (abs_nonneg _) h.δ_pos.le
  obtain ⟨dK, hdK⟩ := Finite.exists_max κd
  obtain ⟨dS, hdS⟩ := Finite.exists_max S
  have hκ1 := hκd1 dK
  have hM0 : 0 ≤ S dS := (hload dS).1.le
  set r := (1 - κd dK) / (2 * (1 + S dS)) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by positivity)
  have hrM : r * S dS ≤ (1 - κd dK) / 2 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq0 : 0 ≤ κd dK + r * S dS := add_nonneg (hκd0 dK) (mul_nonneg hr0.le hM0)
  have hq1 : κd dK + r * S dS < 1 := by linarith
  refine ⟨r, hr0, κd dK + r * S dS, hq0, hq1, fun s hs hsr x hx k => ?_⟩
  induction k with
  | zero => intro t; simpa using hx t
  | succ k ih =>
    intro t
    have hsk0 : 0 ≤ (κd dK + r * S dS) ^ k * s := mul_nonneg (pow_nonneg hq0 k) hs
    have hskr : (κd dK + r * S dS) ^ k * s ≤ r :=
      (mul_le_of_le_one_left hs (pow_le_one₀ hq0 hq1.le)).trans hsr
    have hstep := h.dbmfMap_sub_le hxs hfxs hsk0 ih t
    rw [Function.iterate_succ_apply']
    have hb : κd t + (κd dK + r * S dS) ^ k * s * S t ≤ κd dK + r * S dS :=
      add_le_add (hdK t) (mul_le_mul hskr (hdS t) (hload t).1.le hr0.le)
    calc |P.dbmfMap (P.dbmfMap^[k] x) t - xs t|
        ≤ (κd dK + r * S dS) ^ k * s * xs t * (κd t + (κd dK + r * S dS) ^ k * s * S t) := hstep
      _ ≤ (κd dK + r * S dS) ^ k * s * xs t * (κd dK + r * S dS) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg hsk0 (hxs t).1.le)
      _ = (κd dK + r * S dS) ^ (k + 1) * s * xs t := by ring

-- Under `Hyps`, `δ + β (d_avg + d_max) ≤ 1`, a class `p` of positive degree and a fixed point `xs`
-- with `0 < xs < 1`: `xs` is Lyapunov stable in `ℝ^ι` and attracts every orbit from a ball around
-- it, by `endemic_contraction`, as `‖x - xs‖ < s min_t xs_t` gives `|x_t - xs_t| ≤ s xs_t`.
omit [DecidableEq ι] in
private theorem Hyps.endemic_locally_stable (h : Hyps P) {p : ι} (hp : 1 ≤ P.deg p)
    (hH2 : P.δ + P.β * (P.avgDegree + P.maxDegree) ≤ 1) {xs : ι → ℝ}
    (hxs : ∀ d, 0 < xs d ∧ xs d < 1) (hfxs : P.dbmfMap xs = xs) :
    (∀ ε > 0, ∃ η > 0, ∀ x : ι → ℝ, ‖x - xs‖ < η → ∀ k, ‖P.dbmfMap^[k] x - xs‖ < ε) ∧
    ∃ η > 0, ∀ x : ι → ℝ, ‖x - xs‖ < η → Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 xs) := by
  have : Nonempty ι := ⟨p⟩
  obtain ⟨r, hr0, q, hq0, hq1, hcon⟩ := h.endemic_contraction hp hH2 hxs hfxs
  obtain ⟨dm, hdm⟩ := Finite.exists_min xs
  obtain ⟨dM, hdM⟩ := Finite.exists_max xs
  have hm := (hxs dm).1
  have hxM := (hxs dM).1
  have hball : ∀ s, 0 ≤ s → ∀ x : ι → ℝ, ‖x - xs‖ < s * xs dm →
      ∀ t, |x t - xs t| ≤ s * xs t := fun s hs x hx t => by
    have := (norm_le_pi_norm (x - xs) t).trans_lt hx
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    exact this.le.trans (mul_le_mul_of_nonneg_left (hdm t) hs)
  refine ⟨fun ε hε => ?_, ⟨r * xs dm, mul_pos hr0 hm, fun x hx => ?_⟩⟩
  · set s := min r (ε / (2 * xs dM)) with hs_def
    have hs : 0 < s := lt_min hr0 (by positivity)
    refine ⟨s * xs dm, mul_pos hs hm, fun x hx k => ?_⟩
    have hb := hcon s hs.le (min_le_left _ _) x (hball s hs.le x hx) k
    rw [pi_norm_lt_iff hε]
    intro t
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have hxMne := hxM.ne'
    calc |P.dbmfMap^[k] x t - xs t| ≤ q ^ k * s * xs t := hb t
      _ ≤ 1 * s * xs dM :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le) hs.le) (hdM t)
            (hxs t).1.le (by rw [one_mul]; exact hs.le)
      _ = s * xs dM := by ring
      _ ≤ ε / (2 * xs dM) * xs dM := mul_le_mul_of_nonneg_right (min_le_right _ _) hxM.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · have hb := hcon r hr0.le le_rfl x (hball r hr0.le x hx)
    refine tendsto_pi_nhds.2 fun t => ?_
    have hlim : Tendsto (fun k : ℕ => q ^ k * r * xs t) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (r * xs t)
      simpa [mul_assoc] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact hb k t) hlim

/-! ### Above the threshold: monotonicity and global attraction -/

-- Under `Hyps` and `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, `f` is monotone on the box.
omit [DecidableEq ι] in
private theorem Hyps.monotone_on_box (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {x y : ι → ℝ}
    (hx : x ∈ Icc (0 : ι → ℝ) 1) (hy : y ∈ Icc (0 : ι → ℝ) 1) (hxy : x ≤ y) :
    P.dbmfMap x ≤ P.dbmfMap y := by
  intro d
  have hBx : (P.infectionMatrix *ᵥ x) d ≤ 1 - P.δ := by
    linarith [h.mulVec_le hx d, h.sum_infectionMatrix_le d]
  have hBxy := h.mulVec_mono hxy d
  have h1 := mul_nonneg (sub_nonneg.2 (hxy d)) (sub_nonneg.2 hBx)
  have h2 := mul_nonneg (sub_nonneg.2 (hy.2 d)) (sub_nonneg.2 hBxy)
  simp only [dbmfMap]
  simp only [Pi.one_apply] at h2
  nlinarith

-- Under `Hyps` and `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, `x ≤ y` in the box gives
-- `f^[k] x ≤ f^[k] y`.
omit [DecidableEq ι] in
private theorem Hyps.iterate_mono (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {x y : ι → ℝ}
    (hx : x ∈ Icc (0 : ι → ℝ) 1) (hy : y ∈ Icc (0 : ι → ℝ) 1) (hxy : x ≤ y) (k : ℕ) :
    P.dbmfMap^[k] x ≤ P.dbmfMap^[k] y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h.monotone_on_box hE ((h.mapsTo (h.row_of hE)).iterate k hx)
      ((h.mapsTo (h.row_of hE)).iterate k hy) ih

-- Under `Hyps`, `f(c x) ≥ c f(x)` for `0 ≤ c ≤ 1` and `x` in the box.
omit [DecidableEq ι] in
private theorem Hyps.smul_le_dbmfMap_smul (h : Hyps P) {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : c • P.dbmfMap x ≤ P.dbmfMap (c • x) := by
  intro d
  have hB := h.mulVec_nonneg hx.1 d
  have key := mul_nonneg (mul_nonneg (mul_nonneg hc0 hB) (hx.1 d)) (sub_nonneg.2 hc1)
  simp only [dbmfMap, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  nlinarith

-- Under `Hyps`, `δ + β n (d_avg + d_max) / (n - 1) ≤ 1` and with a class of positive degree,
-- two steps of `f` take every nonzero state of the box to a positive one.
omit [DecidableEq ι] in
private theorem Hyps.pos_iterate_two (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {p : ι}
    (hp : 1 ≤ P.deg p) {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) (hy0 : y ≠ 0) (d : ι) :
    0 < P.dbmfMap (P.dbmfMap y) d := by
  have hδ1 : P.δ < 1 := by
    have h1 := h.sum_infectionMatrix_le p
    have h2 : 0 < ∑ t, P.infectionMatrix p t :=
      (h.infectionMatrix_pos (Or.inl hp)).trans_le (Finset.single_le_sum
        (f := fun t => P.infectionMatrix p t) (fun t _ => h.infectionMatrix_nonneg p t)
        (Finset.mem_univ p))
    linarith
  -- a state of the box with a positive class of positive degree is mapped to a positive state
  have step : ∀ z ∈ Icc (0 : ι → ℝ) 1, ∀ q, 1 ≤ P.deg q → 0 < z q → ∀ d, 0 < P.dbmfMap z d := by
    intro z hz q hq hzq d
    have hBz : 0 < (P.infectionMatrix *ᵥ z) d := h.mulVec_pos hz.1 (Or.inr hq) hzq
    have hz0 := hz.1 d
    have hz1 := hz.2 d
    simp only [Pi.zero_apply, Pi.one_apply] at hz0 hz1
    simp only [dbmfMap]
    rcases hz0.lt_or_eq with hzd | hzd
    · nlinarith [mul_nonneg (sub_nonneg.2 hz1) hBz.le]
    · rw [← hzd]
      linarith
  have hfy := h.mapsTo (h.row_of hE) hy
  apply step _ hfy p hp
  by_cases hq : ∃ q, 1 ≤ P.deg q ∧ 0 < y q
  · obtain ⟨q, hq, hyq⟩ := hq
    exact step y hy q hq hyq p
  · push Not at hq
    obtain ⟨-, t, ht⟩ := Pi.lt_def.1 (lt_of_le_of_ne hy.1 (Ne.symm hy0))
    have hyp : y p = 0 := le_antisymm (hq p hp) (hy.1 p)
    simp only [dbmfMap, hyp, mul_zero, sub_zero, one_mul, zero_add]
    exact h.mulVec_pos hy.1 (Or.inl hp) ht

-- Under `Hyps` and `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, the iterates from a state `z` of
-- the box increase if `z ≤ f z` and decrease if `f z ≤ z`.
omit [DecidableEq ι] in
private theorem Hyps.monotone_iterate (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {z : ι → ℝ}
    (hz : z ∈ Icc (0 : ι → ℝ) 1) (hzf : z ≤ P.dbmfMap z) : Monotone fun j => P.dbmfMap^[j] z :=
  monotone_nat_of_le_succ fun j => by
    simp only [Function.iterate_succ_apply]
    exact h.iterate_mono hE hz (h.mapsTo (h.row_of hE) hz) hzf j

omit [DecidableEq ι] in
private theorem Hyps.antitone_iterate (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {z : ι → ℝ}
    (hz : z ∈ Icc (0 : ι → ℝ) 1) (hfz : P.dbmfMap z ≤ z) : Antitone fun j => P.dbmfMap^[j] z :=
  antitone_nat_of_succ_le fun j => by
    simp only [Function.iterate_succ_apply]
    exact h.iterate_mono hE (h.mapsTo (h.row_of hE) hz) hz hfz j

-- Under `Hyps`, `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, with a class of positive degree and
-- `xs` with `0 < xs < 1` whose equilibria in the box are exactly `0` and `xs`: every orbit from
-- a nonzero state of the box tends to `xs`. After two steps the orbit lies between the iterates
-- of `c xs` and of `1`, which converge monotonically to equilibria other than `0`.
omit [DecidableEq ι] in
private theorem Hyps.tendsto_endemic (h : Hyps P)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) {p : ι}
    (hp : 1 ≤ P.deg p) {xs : ι → ℝ} (hxs : ∀ d, 0 < xs d ∧ xs d < 1)
    (hfix : ∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs)
    {y : ι → ℝ} (hy : y ∈ Icc (0 : ι → ℝ) 1) (hy0 : y ≠ 0) :
    Tendsto (fun k => P.dbmfMap^[k] y) atTop (𝓝 xs) := by
  have : Nonempty ι := ⟨p⟩
  have hxs_box : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨fun d => (hxs d).1.le, fun d => (hxs d).2.le⟩
  have hfxs : P.dbmfMap xs = xs := (hfix xs hxs_box).2 (Or.inr rfl)
  have hy2 : P.dbmfMap (P.dbmfMap y) ∈ Icc (0 : ι → ℝ) 1 :=
    h.mapsTo (h.row_of hE) (h.mapsTo (h.row_of hE) hy)
  have hy2pos := h.pos_iterate_two hE hp hy hy0
  obtain ⟨d0, hd0⟩ := Finite.exists_min fun d => P.dbmfMap (P.dbmfMap y) d / xs d
  set c := min 1 (P.dbmfMap (P.dbmfMap y) d0 / xs d0) with hc_def
  have hc0 : 0 < c := lt_min one_pos (div_pos (hy2pos d0) (hxs d0).1)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcxs : c • xs ≤ P.dbmfMap (P.dbmfMap y) := fun d => by
    have : c ≤ P.dbmfMap (P.dbmfMap y) d / xs d := (min_le_right _ _).trans (hd0 d)
    rw [le_div_iff₀ (hxs d).1] at this
    simpa [smul_eq_mul, mul_comm] using this
  have hcxs_le : c • xs ≤ xs := fun d => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [(hxs d).1]
  have hlo_box : c • xs ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun d => by simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hxs d).1],
      hcxs_le.trans hxs_box.2⟩
  have hone_box : (1 : ι → ℝ) ∈ Icc (0 : ι → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the lower iterates increase to `xs`
  have hL0 : c • xs ≤ P.dbmfMap (c • xs) := by
    simpa [hfxs] using h.smul_le_dbmfMap_smul hxs_box hc0.le hc1
  have hLmono := h.monotone_iterate hE hlo_box hL0
  have hLle : ∀ k, P.dbmfMap^[k] (c • xs) ≤ xs := fun k => by
    simpa [Function.iterate_fixed hfxs] using h.iterate_mono hE hlo_box hxs_box hcxs_le k
  have hLbdd : BddAbove (Set.range fun k => P.dbmfMap^[k] (c • xs)) :=
    ⟨xs, by rintro _ ⟨k, rfl⟩; exact hLle k⟩
  have hLlim := tendsto_atTop_ciSup hLmono hLbdd
  have hℓ_lo : c • xs ≤ ⨆ k, P.dbmfMap^[k] (c • xs) := le_ciSup hLbdd 0
  have hℓ_box : (⨆ k, P.dbmfMap^[k] (c • xs)) ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨hlo_box.1.trans hℓ_lo, (ciSup_le hLle).trans hxs_box.2⟩
  have hℓ : (⨆ k, P.dbmfMap^[k] (c • xs)) = xs := by
    rcases (hfix _ hℓ_box).1
      (isFixedPt_of_tendsto_iterate hLlim continuous_dbmfMap.continuousAt) with h0 | h1
    · exfalso
      have := hℓ_lo p
      rw [h0] at this
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      nlinarith [(hxs p).1]
    · exact h1
  -- the upper iterates decrease to `xs`
  have hU0 : P.dbmfMap 1 ≤ 1 := fun d => by
    simp only [dbmfMap, Pi.one_apply, sub_self, zero_mul, add_zero, mul_one]
    linarith [h.δ_pos]
  have hUanti := h.antitone_iterate hE hone_box hU0
  have hUge : ∀ k, xs ≤ P.dbmfMap^[k] 1 := fun k => by
    simpa [Function.iterate_fixed hfxs] using h.iterate_mono hE hxs_box hone_box hxs_box.2 k
  have hUbdd : BddBelow (Set.range fun k => P.dbmfMap^[k] (1 : ι → ℝ)) :=
    ⟨xs, by rintro _ ⟨k, rfl⟩; exact hUge k⟩
  have hUlim := tendsto_atTop_ciInf hUanti hUbdd
  have hυ_lo : xs ≤ ⨅ k, P.dbmfMap^[k] (1 : ι → ℝ) := le_ciInf hUge
  have hυ_box : (⨅ k, P.dbmfMap^[k] (1 : ι → ℝ)) ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨hxs_box.1.trans hυ_lo, ciInf_le hUbdd 0⟩
  have hυ : (⨅ k, P.dbmfMap^[k] (1 : ι → ℝ)) = xs := by
    rcases (hfix _ hυ_box).1
      (isFixedPt_of_tendsto_iterate hUlim continuous_dbmfMap.continuousAt) with h0 | h1
    · exfalso
      have := hυ_lo p
      rw [h0, Pi.zero_apply] at this
      linarith [(hxs p).1, this]
    · exact h1
  rw [hℓ] at hLlim
  rw [hυ] at hUlim
  have hy2lim : Tendsto (fun k => P.dbmfMap^[k] (P.dbmfMap (P.dbmfMap y))) atTop (𝓝 xs) := by
    refine tendsto_pi_nhds.2 fun d => ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (((continuous_apply d).tendsto _).comp hLlim) (((continuous_apply d).tendsto _).comp hUlim)
      (fun k => h.iterate_mono hE hlo_box hy2 hcxs k d)
      (fun k => h.iterate_mono hE hy2 hone_box hy2.2 k d)
  refine (tendsto_add_atTop_iff_nat 2).1 (hy2lim.congr fun k => ?_)
  simp only [Function.iterate_succ_apply]

end Parameters

open Parameters

/-- **Spectral threshold for the activity-driven SIS DBMF map.** Let `P` be parameters of the
activity-driven SIS epidemic on a finite type `ι` of degree classes, with `0 < δ ≤ 1`, `β > 0`,
`0 < π_{d,S} ≤ 1` and `0 < π_{d,X} ≤ 1`, fractions `m_d > 0` with `∑_d m_d = 1`, and degrees
`deg d < n`. Let `f` be the DBMF map (`dbmfMap`), `F` the threshold matrix (`thresholdMatrix`),
`ρ(F)` the largest modulus of a complex eigenvalue of `F`
(`spectralRadius ℂ (F.map (algebraMap ℝ ℂ))`), `d_avg = ∑_d m_d deg d` (`avgDegree`) and `d_max`
the largest degree (`maxDegree`). Norms are sup norms. Then:

1. if `ρ(F) ≤ 1`, then `0` is the only `x` in the box `[0, 1]^ι` with `f x = x`, and it is
   locally asymptotically stable relative to the box: for every `ε > 0` there is `η > 0` such
   that every orbit `k ↦ f^[k] x` with `x` in the box and `‖x‖ < η` has `‖f^[k] x‖ < ε` for all
   `k`, and there is `η > 0` such that every orbit starting in the box at a state `x` with
   `‖x‖ < η` tends to `0`;
2. if `ρ(F) > 1`, then there is `x*` in the box with `x*_d > 0` for every class `d` such that the
   `x` in the box with `f x = x` are exactly `0` and `x*`; and if moreover
   `δ + β (d_avg + d_max) ≤ 1`, then `x*` is locally asymptotically stable relative to the box:
   for every `ε > 0` there is `η > 0` such that every orbit starting in the box at a state `x`
   with `‖x - x*‖ < η` has `‖f^[k] x - x*‖ < ε` for all `k`, and there is `η > 0` such that every
   orbit starting in the box at a state `x` with `‖x - x*‖ < η` tends to `x*`.

Source: A. R. Hota, T. Sneh and K. Gupta, arXiv:2011.00445v2, Proposition 4.4, for the DBMF
approximation (4.3) of Definition 4.3 with the degrees and fractions of Section 2, which calls
`0` and `x*` asymptotically stable, in the box, without defining stability; they are read here
as locally asymptotically stable relative to the box. The source states the proposition under
`β (d_avg + d_max) ≤ 1`, and `δ + β (d_avg + d_max) ≤ 1` for the stability of `x*`; the first is
not needed here, and the second is the condition of item 2. It also states that the box is
invariant, that every orbit from the box tends to `0` when `ρ(F) ≤ 1`, and that every orbit
from the box other than `0` tends to `x*`, from a theorem whose hypotheses make the box invariant,
after bounding the row sums of `F - (1 - δ) I` "where we assume n ≃ n−1" (Appendix A.2.2). Under
the source's conditions the box need not be invariant (see the test file), and these clauses are
proved here only under `β n (d_avg + d_max) / (n - 1) ≤ 1` and
`δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, in `dbmf_mapsTo_box`, `dbmf_disease_free_attracts` and
`dbmf_endemic_attracts`. Derived here, and not stated in the source, are `x*_d < 1`
(`dbmf_equilibrium_lt_one`) and the stability of `x*` for perturbations anywhere in `ℝ^ι`
(`dbmf_endemic_stable`). The source also assumes `β ≤ 1` and takes the classes to be the
occurring degrees `D ⊂ {1, 2, …, d_max}`, which are distinct (its Section 2); the theorem holds
without these: `β > 1` is allowed, and classes may have degree `0` or share a degree. -/
theorem dbmf_threshold {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Parameters ι)
    (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β)
    (hπS : ∀ d, 0 < P.πS d ∧ P.πS d ≤ 1) (hπX : ∀ d, 0 < P.πX d ∧ P.πX d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1) (hdeg : ∀ d, P.deg d < P.n) :
    (spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 →
      (∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η → ∀ k, ‖P.dbmfMap^[k] x‖ < ε) ∧
      ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x‖ < η →
        Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 0)) ∧
    (1 < spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) →
      ∃ xs ∈ Icc (0 : ι → ℝ) 1, (∀ d, 0 < xs d) ∧
        (∀ x ∈ Icc (0 : ι → ℝ) 1, P.dbmfMap x = x ↔ x = 0 ∨ x = xs) ∧
        (P.δ + P.β * (P.avgDegree + P.maxDegree) ≤ 1 →
          (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x - xs‖ < η →
            ∀ k, ‖P.dbmfMap^[k] x - xs‖ < ε) ∧
          ∃ η > 0, ∀ x ∈ Icc (0 : ι → ℝ) 1, ‖x - xs‖ < η →
            Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 xs))) := by
  have h : Hyps P := ⟨hδ, hδ1, hβ, fun d => (hπS d).1, fun d => (hπS d).2, fun d => (hπX d).1,
    fun d => (hπX d).2, hm, hm1, hdeg⟩
  have : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp at hm1
  refine ⟨fun hρ => ⟨fun x hx => ⟨h.eq_zero_of_fixed hρ hx.1, fun hx0 => hx0 ▸ dbmfMap_zero⟩,
    h.stable_zero hρ, h.attracts_zero hρ⟩, fun hρ => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, 1 ≤ P.deg p := by
    by_contra hc
    push Not at hc
    exact (h.spectralRadius_le_one_of_forall fun d => by have := hc d; omega).not_gt hρ
  obtain ⟨xs, hxs, hfix⟩ := h.above hp hρ
  have hbox : xs ∈ Icc (0 : ι → ℝ) 1 := ⟨fun d => (hxs d).1.le, fun d => (hxs d).2.le⟩
  have hfxs : P.dbmfMap xs = xs := (hfix xs hbox).2 (Or.inr rfl)
  refine ⟨xs, hbox, fun d => (hxs d).1, hfix, fun hH2 => ?_⟩
  obtain ⟨hst, η, hη, hat⟩ := h.endemic_locally_stable hp hH2 hxs hfxs
  refine ⟨fun ε hε => ?_, η, hη, fun x _ hx => hat x hx⟩
  obtain ⟨η', hη', hst'⟩ := hst ε hε
  exact ⟨η', hη', fun x _ hx k => hst' x hx k⟩

/-- **The box is invariant under the activity-driven SIS DBMF map.** Let `P` be parameters of the
activity-driven SIS epidemic with the hypotheses of `dbmf_threshold` and
`β n (d_avg + d_max) / (n - 1) ≤ 1`, where `d_avg = ∑_d m_d deg d` (`avgDegree`) and `d_max` is
the largest degree (`maxDegree`); divisions use the convention `x / 0 = 0`, so for `n = 1`, where
every degree is `0`, the condition reads `0 ≤ 1`. Then the DBMF map (`dbmfMap`) sends the box
`[0, 1]^ι` into itself: each row sum of `B` is at most `β n (d_avg + d_max) / (n - 1)`.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states the invariance under `β (d_avg + d_max) ≤ 1`, under which it fails:
in the test file, `n = 3`, one class of degree `1` and `π_{d,S} = π_{d,X} = 1`, with `β = 1/2` and
`δ = 1/10000`, send `9/10` to `1.00116`. -/
theorem dbmf_mapsTo_box {ι : Type*} [Fintype ι] (P : Parameters ι)
    (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β)
    (hπS : ∀ d, 0 < P.πS d ∧ P.πS d ≤ 1) (hπX : ∀ d, 0 < P.πX d ∧ P.πX d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1) (hdeg : ∀ d, P.deg d < P.n)
    (hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1) :
    MapsTo P.dbmfMap (Icc 0 1) (Icc 0 1) :=
  Hyps.mapsTo ⟨hδ, hδ1, hβ, fun d => (hπS d).1, fun d => (hπS d).2, fun d => (hπX d).1,
    fun d => (hπX d).2, hm, hm1, hdeg⟩ hrow

/-- **Below the threshold every orbit from the box tends to `0`.** Let `P` be parameters of the
activity-driven SIS epidemic with the hypotheses of `dbmf_mapsTo_box`, and let `ρ(F) ≤ 1`, with
`F` and `ρ(F)` as in `dbmf_threshold`. Then every orbit `k ↦ f^[k] x` of the DBMF map `f`
(`dbmfMap`) starting in the box `[0, 1]^ι` tends to `0`. With `dbmf_threshold`, `0` is then
asymptotically stable relative to the box, with domain of attraction the box.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states it under `β (d_avg + d_max) ≤ 1`, under which the box need not be
invariant; the proof here, by a Lyapunov function on the compact box, uses the invariance. -/
theorem dbmf_disease_free_attracts {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Parameters ι)
    (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β)
    (hπS : ∀ d, 0 < P.πS d ∧ P.πS d ≤ 1) (hπX : ∀ d, 0 < P.πX d ∧ P.πX d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1) (hdeg : ∀ d, P.deg d < P.n)
    (hrow : P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1)
    (hρ : spectralRadius ℂ (P.thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1) :
    ∀ x ∈ Icc (0 : ι → ℝ) 1, Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 0) := by
  have h : Hyps P := ⟨hδ, hδ1, hβ, fun d => (hπS d).1, fun d => (hπS d).2, fun d => (hπX d).1,
    fun d => (hπX d).2, hm, hm1, hdeg⟩
  have : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    simp at hm1
  exact (h.below hrow hρ).2.2

/-- **Every orbit from the box other than `0` tends to the endemic equilibrium.** Let `P` be
parameters of the activity-driven SIS epidemic with the hypotheses of `dbmf_threshold` and
`δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, with `d_avg` and `d_max` as in `dbmf_mapsTo_box`, and let
`x* ≠ 0` be in the box `[0, 1]^ι` with `f x* = x*`, where `f` is the DBMF map (`dbmfMap`); by
`dbmf_threshold` there is such an `x*` exactly when `ρ(F) > 1`, and it is the endemic
equilibrium. Then every orbit starting in the box at a state other than `0` tends to `x*`. With
`dbmf_threshold`, under whose condition `δ + β (d_avg + d_max) ≤ 1` this one falls, `x*` is then
asymptotically stable relative to the box, with domain of attraction the box without `0`.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states it under `δ + β (d_avg + d_max) ≤ 1`, under which the box need not be
invariant (test file); the proof here, which uses that `f` maps the box into itself monotonically,
needs the factor `n / (n - 1)`. -/
theorem dbmf_endemic_attracts {ι : Type*} [Fintype ι] (P : Parameters ι)
    (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β)
    (hπS : ∀ d, 0 < P.πS d ∧ P.πS d ≤ 1) (hπX : ∀ d, 0 < P.πX d ∧ P.πX d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1) (hdeg : ∀ d, P.deg d < P.n)
    (hE : P.δ + P.β * P.n * (P.avgDegree + P.maxDegree) / (P.n - 1) ≤ 1)
    {xs : ι → ℝ} (hxs : xs ∈ Icc (0 : ι → ℝ) 1) (hxs0 : xs ≠ 0) (hfxs : P.dbmfMap xs = xs) :
    ∀ x ∈ Icc (0 : ι → ℝ) 1, x ≠ 0 → Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 xs) := by
  have h : Hyps P := ⟨hδ, hδ1, hβ, fun d => (hπS d).1, fun d => (hπS d).2, fun d => (hπX d).1,
    fun d => (hπX d).2, hm, hm1, hdeg⟩
  obtain ⟨p, hp⟩ := h.exists_deg_pos_of_fixed hxs0 hfxs
  obtain ⟨hxs', hfix⟩ := h.endemic_of_fixed hxs hxs0 hfxs
  exact fun x hx hx0 => h.tendsto_endemic hE hp hxs' hfix hx hx0

/-- **The endemic equilibrium is locally asymptotically stable in `ℝ^ι`.** Let `P` be parameters of
the activity-driven SIS epidemic with the hypotheses of `dbmf_threshold` and
`δ + β (d_avg + d_max) ≤ 1`, with `d_avg` and `d_max` as in `dbmf_mapsTo_box`, and let `x* ≠ 0`
be in the box `[0, 1]^ι` with `f x* = x*`, where `f` is the DBMF map (`dbmfMap`); by
`dbmf_threshold` there is such an `x*` exactly when `ρ(F) > 1`, and it is the endemic
equilibrium. Then `x*` is locally asymptotically stable for perturbations anywhere in `ℝ^ι`: for
every `ε > 0` there is `η > 0` such that every `x : ι → ℝ` with `‖x - x*‖ < η` (the sup norm) has
`‖f^[k] x - x*‖ < ε` for all `k`, and there is `η > 0` such that every orbit starting at a state
`x : ι → ℝ` with `‖x - x*‖ < η` tends to `x*`. `dbmf_threshold` states this for orbits starting
in the box.

Derived here, not the source's: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, calls `x*` asymptotically stable, with domain of attraction
`[0, 1]^{|D|} \ {0}`, without defining stability. -/
theorem dbmf_endemic_stable {ι : Type*} [Fintype ι] (P : Parameters ι)
    (hδ : 0 < P.δ) (hδ1 : P.δ ≤ 1) (hβ : 0 < P.β)
    (hπS : ∀ d, 0 < P.πS d ∧ P.πS d ≤ 1) (hπX : ∀ d, 0 < P.πX d ∧ P.πX d ≤ 1)
    (hm : ∀ d, 0 < P.m d) (hm1 : ∑ d, P.m d = 1) (hdeg : ∀ d, P.deg d < P.n)
    (hH2 : P.δ + P.β * (P.avgDegree + P.maxDegree) ≤ 1)
    {xs : ι → ℝ} (hxs : xs ∈ Icc (0 : ι → ℝ) 1) (hxs0 : xs ≠ 0) (hfxs : P.dbmfMap xs = xs) :
    (∀ ε > 0, ∃ η > 0, ∀ x : ι → ℝ, ‖x - xs‖ < η → ∀ k, ‖P.dbmfMap^[k] x - xs‖ < ε) ∧
    ∃ η > 0, ∀ x : ι → ℝ, ‖x - xs‖ < η → Tendsto (fun k => P.dbmfMap^[k] x) atTop (𝓝 xs) := by
  have h : Hyps P := ⟨hδ, hδ1, hβ, fun d => (hπS d).1, fun d => (hπS d).2, fun d => (hπX d).1,
    fun d => (hπX d).2, hm, hm1, hdeg⟩
  obtain ⟨p, hp⟩ := h.exists_deg_pos_of_fixed hxs0 hfxs
  exact h.endemic_locally_stable hp hH2 (h.endemic_of_fixed hxs hxs0 hfxs).1 hfxs

/-- **Equilibria of the activity-driven SIS DBMF map lie below `1`.** For parameters `P` with
`δ ≠ 0`, every `x` in the box `[0, 1]^ι` with `f x = x`, where `f` is the DBMF map (`dbmfMap`),
has `x_d < 1` for every class `d`: at a fixed point `δ x_d = (1 - x_d) (B x)_d`, so `x_d = 1`
would make `δ = 0`. With `dbmf_threshold`, the endemic equilibrium `x*` has `0 < x*_d < 1`; this
needs no other hypothesis.

Derived here, not stated in the source: Proposition 4.4 of A. R. Hota, T. Sneh and K. Gupta,
arXiv:2011.00445v2, states `x*_d > 0` only. -/
theorem dbmf_equilibrium_lt_one {ι : Type*} [Fintype ι] (P : Parameters ι) (hδ : P.δ ≠ 0)
    {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) (hfx : P.dbmfMap x = x) (d : ι) : x d < 1 := by
  refine lt_of_le_of_ne (hx.2 d) fun h1 => hδ ?_
  have h1' : x d = 1 := h1
  have h := congrFun hfx d
  simp only [dbmfMap, h1'] at h
  linarith

end Domains.Biology.Epidemiology.ActivityDrivenSIS
