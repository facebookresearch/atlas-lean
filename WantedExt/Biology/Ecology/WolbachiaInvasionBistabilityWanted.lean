/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Bistability and threshold manifold of the reduced Wolbachia invasion model

Vicencio, Vasilieva and Gajardo study the densities `N` of wild and `W` of *Wolbachia*-carrying
adult mosquitoes in the reduced model

`N' = ρ_N N · N / (N + W) - α_N N - β_N N (N + W)`, `W' = ρ_W W - α_W W - β_W W (N + W)`,

where the factor `N / (N + W)` encodes cytoplasmic incompatibility and `W` is recruited only from
`W` (maternal transmission). This module defines the model on the closed quadrant `ℝ²₊`, its
equilibria, the competitive order `≤_K` of the cone `K = ℝ₊ × ℝ₋` and the basins of attraction,
and states its dissipativity, the stability of its equilibria, its monotonicity, the order
intervals inside the two basins and the threshold set separating them. States are indexed by
`Fin 2`: `0` for `N` and `1` for `W`.

## Main definitions

* `Params.field`, `Params.IsForwardSolution`, `Params.basin`, `KLe`.

## Main statements

* `wolbachiaInvasion_bistability`.

## References

* D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple model of
  Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and Engineering* 20
  (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1, Sections 2–5.
* H. L. Smith, *Monotone Dynamical Systems*, Mathematical Surveys and Monographs 41, American
  Mathematical Society, 1995, Chapter 1.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.WolbachiaInvasionBistabilityWanted

open Filter Topology Set

noncomputable section

/-- The parameters of the reduced *Wolbachia* invasion model: fecundities `ρ_N, ρ_W`, natural
mortalities `α_N, α_W` and competition coefficients `β_N, β_W` of the wild and the
*Wolbachia*-carrying mosquitoes.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Section 2, system (1). -/
structure Params where
  /-- Fecundity `ρ_N` of wild mosquitoes. -/
  ρN : ℝ
  /-- Fecundity `ρ_W` of *Wolbachia* carriers. -/
  ρW : ℝ
  /-- Natural mortality `α_N` of wild mosquitoes. -/
  αN : ℝ
  /-- Natural mortality `α_W` of *Wolbachia* carriers. -/
  αW : ℝ
  /-- Competition coefficient `β_N` of wild mosquitoes. -/
  βN : ℝ
  /-- Competition coefficient `β_W` of *Wolbachia* carriers. -/
  βW : ℝ

namespace Params

/-- The parameter assumptions: all parameters positive, survival of each population in isolation
(`ρ_N > α_N`, `ρ_W > α_W`, the source's (2)) and `N♯ > W♯` (the source's (9)), which makes the
coexistence equilibrium positive.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Sections 2–3, conditions (2) and (9). -/
def Admissible (P : Params) : Prop :=
  0 < P.ρN ∧ 0 < P.ρW ∧ 0 < P.αN ∧ 0 < P.αW ∧ 0 < P.βN ∧ 0 < P.βW ∧ P.αN < P.ρN ∧
    P.αW < P.ρW ∧ (P.ρW - P.αW) / P.βW < (P.ρN - P.αN) / P.βN

/-- The carrying capacity `N♯ = (ρ_N - α_N) / β_N` of the wild population alone.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
eq. (3). -/
def Nsharp (P : Params) : ℝ := (P.ρN - P.αN) / P.βN

/-- The carrying capacity `W♯ = (ρ_W - α_W) / β_W` of the *Wolbachia*-carrying population alone.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
eq. (3). -/
def Wsharp (P : Params) : ℝ := (P.ρW - P.αW) / P.βW

/-- The vector field of the reduced model at `x = (N, W)`:
`(ρ_N N · N / (N + W) - α_N N - β_N N (N + W), ρ_W W - α_W W - β_W W (N + W))`. At the origin
`N / (N + W)` is read as `0` (Lean's `x / 0 = 0`), which is the continuous extension of the field
to `ℝ²₊`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
system (1). -/
def field (P : Params) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.ρN * x 0 * (x 0 / (x 0 + x 1)) - P.αN * x 0 - P.βN * x 0 * (x 0 + x 1),
    P.ρW * x 1 - P.αW * x 1 - P.βW * x 1 * (x 0 + x 1)]

end Params

/-- The closed quadrant `ℝ²₊ = {N ≥ 0, W ≥ 0}`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Proposition 1. -/
def quadrant : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- The open quadrant `Int ℝ²₊ = {N > 0, W > 0}`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Proposition 3. -/
def openQuadrant : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1}

/-- The competitive order `X ≤_K Y` induced by the cone `K = ℝ₊ × ℝ₋`: `N_X ≤ N_Y` and
`W_X ≥ W_Y`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Section 4. -/
def KLe (X Y : Fin 2 → ℝ) : Prop := X 0 ≤ Y 0 ∧ Y 1 ≤ X 1

namespace Params

/-- A forward solution of the model in `ℝ²₊`: it starts in `ℝ²₊` and has derivative
`field (x t)` within `[0, ∞)` at every time `t ≥ 0`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Section 4 (the positive semiflow). -/
def IsForwardSolution (P : Params) (x : ℝ → Fin 2 → ℝ) : Prop :=
  x 0 ∈ quadrant ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (P.field (x t)) (Ici 0) t

/-- The box `[0, N♯ + ε] × [0, W♯ + ε]`; for `ε = 0` it is the set `X` of (4), which the source
calls absorbing.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
eq. (4). -/
def box (P : Params) (ε : ℝ) : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ P.Nsharp + ε ∧ 0 ≤ x 1 ∧ x 1 ≤ P.Wsharp + ε}

/-- The extinction equilibrium `E₀ = (0, 0)`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Section 3.2. -/
def E0 : Fin 2 → ℝ := ![0, 0]

/-- The wild-only equilibrium `E_N = (N♯, 0)`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Section 3.2. -/
def EN (P : Params) : Fin 2 → ℝ := ![P.Nsharp, 0]

/-- The *Wolbachia*-only equilibrium `E_W = (0, W♯)`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Section 3.2. -/
def EW (P : Params) : Fin 2 → ℝ := ![0, P.Wsharp]

/-- The *Wolbachia* coordinate `W_c = W♯ (β_N / ρ_N) (N♯ - W♯)` of the coexistence equilibrium.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
eq. (8). -/
def Wc (P : Params) : ℝ := P.Wsharp * (P.βN / P.ρN) * (P.Nsharp - P.Wsharp)

/-- The coexistence equilibrium `E_c = (N_c, W_c)` with `N_c = W♯ - W_c`, so that
`N_c + W_c = W♯`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
eq. (8). -/
def Ec (P : Params) : Fin 2 → ℝ := ![P.Wsharp - P.Wc, P.Wc]

/-- The basin of attraction of `e`: the initial states in `ℝ²₊` all of whose forward solutions
converge to `e`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
eq. (14). -/
def basin (P : Params) (e : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x₀ | x₀ ∈ quadrant ∧ ∀ x, P.IsForwardSolution x → x 0 = x₀ → Tendsto x atTop (𝓝 e)}

/-- Local asymptotic stability of `e` for initial states in `ℝ²₊`: forward solutions starting
close enough to `e` stay within any prescribed distance of `e`, and those starting close enough
converge to `e`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Proposition 2. -/
def IsLocallyAsymptoticallyStable (P : Params) (e : Fin 2 → ℝ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ x, P.IsForwardSolution x → dist (x 0) e < δ →
      ∀ t, 0 ≤ t → dist (x t) e < ε) ∧
    ∃ δ > 0, ∀ x, P.IsForwardSolution x → dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- Instability of `e` in `ℝ²₊`: for some `ε > 0`, arbitrarily close to `e` there are initial
states in `ℝ²₊` whose forward solutions reach distance `ε` from `e`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Proposition 2. -/
def IsUnstable (P : Params) (e : Fin 2 → ℝ) : Prop :=
  ∃ ε > 0, ∀ δ > 0, ∃ x, P.IsForwardSolution x ∧ dist (x 0) e < δ ∧ ∃ t, 0 ≤ t ∧
    ε ≤ dist (x t) e

/-- `e` is a repeller in `ℝ²₊`: for some `r > 0`, every forward solution starting at a state of
`ℝ²₊` other than `e` reaches distance `r` from `e`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Proposition 2 and hypothesis (H2) in the proof of Proposition 5. -/
def IsRepeller (P : Params) (e : Fin 2 → ℝ) : Prop :=
  ∃ r > 0, ∀ x, P.IsForwardSolution x → x 0 ≠ e → ∃ t, 0 ≤ t ∧ r ≤ dist (x t) e

/-- The threshold set `S = ℝ²₊ \ (B_{E_N} ∪ B_{E_W})`: the initial states attracted neither to
`E_N` nor to `E_W`.

Source: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
proof of Proposition 5. -/
def threshold (P : Params) : Set (Fin 2 → ℝ) := quadrant \ (P.basin P.EN ∪ P.basin P.EW)

end Params

open Params

/-- **Bistability and threshold manifold of the reduced *Wolbachia* invasion model.** Assume all
parameters positive, $\rho_N > \alpha_N$, $\rho_W > \alpha_W$ and $N_\sharp > W_\sharp$, where
$N_\sharp = (\rho_N - \alpha_N)/\beta_N$ and $W_\sharp = (\rho_W - \alpha_W)/\beta_W$
(`Admissible`). Write $\le_K$ for the competitive order of the cone $K = \mathbb R_+ \times
\mathbb R_-$ (`KLe`: $N_X \le N_Y$ and $W_X \ge W_Y$) and $B_{E}$ for the basin of an equilibrium
$E$ (`basin`).

0. *Semiflow.* From every state of $\mathbb R^2_+$ there is a forward solution, any two forward
   solutions with the same initial state agree on $[0, \infty)$, and forward solutions stay in
   $\mathbb R^2_+$.
1. *Dissipativity.* The box $[0, N_\sharp] \times [0, W_\sharp]$ is positively invariant and
   attracts every forward solution, and for every $\varepsilon > 0$ every forward solution enters
   $[0, N_\sharp + \varepsilon] \times [0, W_\sharp + \varepsilon]$ and stays there from some time
   on.
2. *Equilibria.* The equilibria in $\mathbb R^2_+$ are exactly $E_0 = (0, 0)$,
   $E_N = (N_\sharp, 0)$, $E_W = (0, W_\sharp)$ and $E_c = (N_c, W_c)$, with
   $W_c = W_\sharp (\beta_N/\rho_N)(N_\sharp - W_\sharp)$ and $N_c = W_\sharp - W_c$; both
   coordinates of $E_c$ are positive.
3. *Stability.* $E_N$ and $E_W$ are locally asymptotically stable, $E_c$ is unstable and $E_0$
   is a repeller.
4. *Monotonicity.* The semiflow is monotone on $\mathbb R^2_+$ for $\le_K$, and strongly
   order-preserving on the open quadrant: for $X \le_K Y$ with $X \ne Y$ in the open quadrant
   there are neighbourhoods $U \ni X$, $V \ni Y$ and a time $t_0 \ge 0$ such that solutions from
   $U$ stay $\le_K$ solutions from $V$ from $t_0$ on.
5. *Order intervals.* Every state $X \ne E_c$ with $E_c \le_K X \le_K E_N$ (that is
   $N_c \le N \le N_\sharp$, $0 \le W \le W_c$) lies in $B_{E_N}$, and every state $X \ne E_c$ with
   $E_W \le_K X \le_K E_c$ (that is $0 \le N \le N_c$, $W_c \le W \le W_\sharp$) lies in $B_{E_W}$.
6. *Threshold manifold.* The set $S = \mathbb R^2_+ \setminus (B_{E_N} \cup B_{E_W})$
   (`threshold`) contains $E_c$ and $E_0$, is positively invariant and unordered for $\le_K$, and
   every state of $S$ other than $E_0$ lies in the open quadrant and converges to $E_c$.
   $S \setminus \{E_0\}$ is the image of a continuous injective curve
   $\gamma : \mathbb R \to \mathbb R^2$ with $\gamma(0) = E_c$, the stable manifold of the saddle
   $E_c$. So $\mathbb R^2_+$ is the disjoint union of $B_{E_N}$,
   $B_{E_W}$ and the threshold set $S$ through $E_c$ (saddle-point behaviour), and a release of
   carriers, which raises $W$, succeeds exactly when it moves the state across $S$ into $B_{E_W}$.

Item 1 corrects the source, which calls $[0, N_\sharp] \times [0, W_\sharp]$ itself absorbing (text
after Proposition 1); from $W(0) = 0$, $N(0) = 2N_\sharp$ one has $N(t) > N_\sharp$ for all $t$. The
invariance of $\mathbb R^2_+$ in item 0 is Proposition 1 (Section 3.1, "Well-posedness of the
model"); the source takes the existence and uniqueness of solutions for granted and does not prove
them. Proposition 2 calls $E_0$ a source (nodal repeller), and its proof shows only that every
neighbourhood of $E_0$ contains states whose solutions converge to $E_N$ or $E_W$; the repeller
property stated here is hypothesis (H2) of the proof of Proposition 5. Strong order preservation is
taken in the sense of Smith (1995), Chapter 1, with a time $t_0$; the source's displayed definition
asks the ordering for all $t > 0$. The curve of item 6 is the source's identification of $S$ with
the stable manifold of $E_c$ (Section 5). Item 6 says "other than $E_0$" because $E_0 \in S$, which
corrects the source's summary of Smith's theorem, where $S$ consists of interior points converging
to $E_c$.

Sources: D. Vicencio, O. Vasilieva and P. Gajardo, "Monotonicity properties arising in a simple
model of Wolbachia invasion for wild mosquito populations", *Mathematical Biosciences and
Engineering* 20 (2023), 1148–1175, https://doi.org/10.3934/mbe.2023053; arXiv:2011.10501v1,
Proposition 1 and Remark 1, Section 3.2 (eq. (8)), Propositions 2–4, Lemma 1, Proposition 5 and
Section 5; H. L. Smith, *Monotone Dynamical Systems*, American Mathematical Society, 1995,
Chapter 1. -/
public theorem_wanted wolbachiaInvasion_bistability (P : Params) (hP : P.Admissible) :
    ((∀ x₀ ∈ quadrant, ∃ x, P.IsForwardSolution x ∧ x 0 = x₀) ∧
      (∀ x y, P.IsForwardSolution x → P.IsForwardSolution y → x 0 = y 0 → EqOn x y (Ici 0)) ∧
      ∀ x, P.IsForwardSolution x → ∀ t, 0 ≤ t → x t ∈ quadrant) ∧
    ((∀ x, P.IsForwardSolution x → x 0 ∈ P.box 0 → ∀ t, 0 ≤ t → x t ∈ P.box 0) ∧
      (∀ x, P.IsForwardSolution x →
        Tendsto (fun t ↦ Metric.infDist (x t) (P.box 0)) atTop (𝓝 0)) ∧
      ∀ ε > 0, ∀ x, P.IsForwardSolution x → ∃ T, ∀ t, T ≤ t → x t ∈ P.box ε) ∧
    ((∀ x ∈ quadrant, P.field x = 0 ↔ x = E0 ∨ x = P.EN ∨ x = P.EW ∨ x = P.Ec) ∧
      P.Ec ∈ openQuadrant) ∧
    (P.IsLocallyAsymptoticallyStable P.EN ∧ P.IsLocallyAsymptoticallyStable P.EW ∧
      P.IsUnstable P.Ec ∧ P.IsRepeller E0) ∧
    ((∀ x y, P.IsForwardSolution x → P.IsForwardSolution y → KLe (x 0) (y 0) →
        ∀ t, 0 ≤ t → KLe (x t) (y t)) ∧
      ∀ X ∈ openQuadrant, ∀ Y ∈ openQuadrant, KLe X Y → X ≠ Y →
        ∃ U ∈ 𝓝 X, ∃ V ∈ 𝓝 Y, ∃ t₀, 0 ≤ t₀ ∧ ∀ x y, P.IsForwardSolution x →
          P.IsForwardSolution y → x 0 ∈ U → y 0 ∈ V → ∀ t, t₀ ≤ t → KLe (x t) (y t)) ∧
    ((∀ X, KLe P.Ec X → KLe X P.EN → X ≠ P.Ec → X ∈ P.basin P.EN) ∧
      ∀ X, KLe P.EW X → KLe X P.Ec → X ≠ P.Ec → X ∈ P.basin P.EW) ∧
    (Disjoint (P.basin P.EN) (P.basin P.EW) ∧ P.Ec ∈ P.threshold ∧ E0 ∈ P.threshold ∧
      (∀ x, P.IsForwardSolution x → x 0 ∈ P.threshold → ∀ t, 0 ≤ t → x t ∈ P.threshold) ∧
      (∀ X ∈ P.threshold, ∀ Y ∈ P.threshold, KLe X Y → X = Y) ∧
      (∀ X ∈ P.threshold, X ≠ E0 → X ∈ openQuadrant ∧ X ∈ P.basin P.Ec) ∧
      ∃ γ : ℝ → Fin 2 → ℝ, Continuous γ ∧ Function.Injective γ ∧ γ 0 = P.Ec ∧
        range γ = P.threshold \ {E0})

end

end WantedExt.Biology.Ecology.WolbachiaInvasionBistabilityWanted
