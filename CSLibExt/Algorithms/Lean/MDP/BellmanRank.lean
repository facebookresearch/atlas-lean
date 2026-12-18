/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.WitnessRank

/-!
# Bellman rank of a contextual decision process and a class of value functions

Let `M : ContextualDecisionProcess X A level` be a model of a finite-horizon contextual
decision process with horizon `H`: contexts `X` partitioned into levels `𝒳₁, …, 𝒳_{H+1}`,
actions `A`, an initial law, transition laws and reward laws on `[0, 1]`. A value function is a
function `f : X → A → ℝ`; on the contexts `𝒳_{h+1}` reached at step `h` it plays the role of the
component `f_{h+1}` of a family `(f_1, …, f_H)`. Each value function `f` comes with a policy
`π_f = pol f`.

## Main definitions

* `ContextualDecisionProcess.bellmanError M f π π' h`: the average Bellman error
  `𝓔(f, π, h) = E[f(x_h, a_h) - r_h - f(x_{h+1}, a_{h+1})]` of `f` at step `h` under the
  roll-in policy `π`. The context `x_h` is reached by running `π` for `h` steps in `M`,
  `a_h = π'(x_h)`, `(r_h, x_{h+1})` is drawn from `M` at `(x_h, a_h)` and
  `a_{h+1} = π'(x_{h+1})`. The term `f(x_{h+1}, a_{h+1})` is `0` when `H ≤ h + 1`, the
  convention `f_{H+1} ≡ 0`.
* `ContextualDecisionProcess.bellmanErrorMatrix M pol 𝓕 h`: the matrix of the average Bellman
  errors `𝓔(f, π_{f'}, h)` of a class `𝓕` of value functions at step `h`, with rows indexed by
  the roll-in function `f'` and columns by `f`.
* `ContextualDecisionProcess.HasBellmanFactorization M pol 𝓕 k ζ`: Bellman factorization with
  `k` coordinates and norm parameter `ζ`: at every step `h < H`, the Bellman error matrix is
  `U Vᵀ` for real matrices `U` and `V` with `k` columns whose rows `ν_h(f') = U f'` and
  `ξ_h(f) = V f` satisfy `‖ν_h(f')‖₂ ‖ξ_h(f)‖₂ ≤ ζ`.
* `ContextualDecisionProcess.bellmanRank M pol 𝓕 ζ`: the least such `k`, in `ℕ∞`, which is `⊤`
  when no `k` admits a factorization.

## Main statements

* `ContextualDecisionProcess.bellmanRank_eq_iSup_boundedFactorizationRank`: the Bellman rank is
  the supremum over the steps `h < H` of `Matrix.boundedFactorizationRank` of the Bellman error
  matrices, since a factorization with fewer coordinates extends by zero coordinates.

## Implementation notes

* Steps are numbered from `0`, as in `CSLibExt.Algorithms.Lean.MDP.WitnessRank`: step `h` here
  is level `h + 1` of the source's numbering `1, …, H`.
* The process is a `ContextualDecisionProcess`: the next reward and context depend only on the
  current context and action, laws of contexts are probability mass functions, and every reward
  lies in `[0, 1]`. The source lets the next reward and context depend on the whole history and
  notes that the history can be taken as the context. The step law `stepLaw` draws the reward and
  the next context independently, where the source draws them from one joint law; the Bellman error
  depends only on the two marginals.
* The definitions assume, as those of `CSLibExt.Algorithms.Lean.MDP.WitnessRank` that take
  expectations over contexts do, that the singletons of `X` are measurable: then every bounded
  function of the context is integrable for a probability mass function, with the expected sum as
  its integral, whatever else the σ-algebra holds.
* The policy `π_f` of each value function is an argument: the source takes the greedy policy
  `π_f(x) = argmax_a f(x, a)`, whose ties it leaves open. No definition here needs `π_f` to be
  greedy.
* The source takes value functions with values in `[0, 1]` that vanish on the contexts
  `x_{H+1}`. No definition here needs the values in `[0, 1]`, and `bellmanError` drops the term
  `f(x_{h+1}, a_{h+1})` at the last step for every `f`.
* The source also assumes that the rewards are nonnegative with total at most `1` almost surely
  (Assumption 1); no definition or result here needs it.
* `ContextualDecisionProcess.bellmanError_optActionValue` relates the definitions to
  `CSLibExt.Algorithms.Lean.MDP.WitnessRank`: at a step with `h + 1 < H`, the average Bellman
  error of the optimal action value `Q_{M'}` of a model `M'` is its model-based `avgBellmanError`.

## References

* [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual Decision
  Processes with Low Bellman Rank are PAC-Learnable* (Sections 2 and 3: Definitions 1, 2 and 5
  and Assumption 1)][jiang2016contextual], arXiv:1610.09512v2.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace ContextualDecisionProcess

variable {X A : Type*} {H : ℕ} {level : X → Fin (H + 1)} [MeasurableSpace X]

/-- **Average Bellman error of a value function in a contextual decision process.** Let $M$ be a
model of a contextual decision process with horizon $H$: contexts $\mathcal{X}$, whose singletons
are measurable, partitioned into levels $\mathcal{X}_1, \dots, \mathcal{X}_{H+1}$, actions
$\mathcal{A}$, an initial law $P_0$ on $\mathcal{X}_1$ and transition laws $P_{x,a}$ from each
level but the last to the next, all probability mass functions, and reward laws $R(x, a)$ on
$[0, 1]$. Let
$f : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$ be a value function, let
$\pi, \pi' : \mathcal{X} \to \mathcal{A}$ be deterministic policies and $h \in \mathbb{N}$. At
step $h$, with roll-in policy $\pi$, the average Bellman error of $f$ is
$$
\mathcal{E}(f, \pi, h) = \mathbb{E}\big[ f(x_h, a_h) - r_h - f(x_{h+1}, a_{h+1}) \big],
$$
where $x_h$ is the context reached by running $\pi$ for $h$ steps in $M$ from its initial
distribution, $a_h = \pi'(x_h)$, $(r_h, x_{h+1})$ draws $r_h \sim R(x_h, a_h)$ and
$x_{h+1} \sim P_{x_h, a_h}$ independently, and $a_{h+1} = \pi'(x_{h+1})$. The term
$f(x_{h+1}, a_{h+1})$ is replaced by $0$ when $H \le h + 1$, so that at the last step
$h = H - 1$ the error is $\mathbb{E}[f(x_h, a_h) - r_h]$. The expectations are Bochner
integrals, $0$ for a function that is not integrable. For a value function $f$ with policy
$\pi_f$ and the roll-in function $f'$, the error is the value at $\pi = \pi_{f'}$ and
$\pi' = \pi_f$.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable*
(Definition 2, Eq. (2))][jiang2016contextual],
stated there, with step $h$ numbered $h + 1$, for a function with values in $[0, 1]$ that
vanishes on the contexts $x_{H+1}$, its greedy policy $\pi'$ and a process whose next reward and
context may depend on the whole history (Definition 1). -/
@[nolint unusedArguments]
noncomputable def bellmanError [MeasurableSingletonClass X]
    (M : ContextualDecisionProcess X A level) (f : X → A → ℝ) (π π' : X → A) (h : ℕ) : ℝ :=
  ∫ x, (f x (π' x) -
      ∫ z, (z.1 + if h + 1 < H then f z.2 (π' z.2) else 0) ∂M.stepLaw x (π' x))
    ∂(M.contextLaw π h).toMeasure

/-- **Bellman error matrix of a class of value functions.** Let $M$ be a model of a contextual
decision process on contexts $\mathcal{X}$, whose singletons are measurable, and actions
$\mathcal{A}$, let $\mathcal{F}$ be a set
of value functions $f : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$, each value function $f$
with a policy $\pi_f$, any deterministic policy given as an argument (the source takes the greedy
policy of $f$), and $h \in \mathbb{N}$. The Bellman error matrix at step $h$ is the real matrix
with rows and columns indexed by $\mathcal{F}$ whose entry in row $f'$ and column $f$ is the
average Bellman error $\mathcal{E}(f, \pi_{f'}, h)$ of $f$ under the roll-in policy
$\pi_{f'}$, with the actions $a_h$ and $a_{h+1}$ chosen by $\pi_f$.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable*
(Section 3)][jiang2016contextual],
stated there for a finite class, the greedy policies $\pi_f$ and each level $h \in [H]$,
numbered $h + 1$ here, with $\mathcal{E}(f, \pi_{f'}, h)$ in row $f$ and column $f'$: the
transpose of the matrix here. -/
noncomputable def bellmanErrorMatrix [MeasurableSingletonClass X]
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ))
    (h : ℕ) : Matrix 𝓕 𝓕 ℝ :=
  fun f' f => M.bellmanError f (pol f') (pol f) h

/-- **Bellman factorization of a contextual decision process and a class of value functions.**
Let $M$ be a model of a contextual decision process with horizon $H$ on contexts $\mathcal{X}$,
whose singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{F}$ be a set of value
functions $f : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$, each value function $f$ with a
policy $\pi_f$, any deterministic policy given as an argument (the source takes the greedy policy
of $f$), let $k \in \mathbb{N}$ and $\zeta \in \mathbb{R}$. The process and $\mathcal{F}$ admit a
Bellman factorization with $k$ coordinates and norm parameter $\zeta$ if for every step $h < H$
there are $\nu_h, \xi_h : \mathcal{F} \to \mathbb{R}^k$ with
$$
\mathcal{E}(f, \pi_{f'}, h) = \langle \nu_h(f'), \xi_h(f) \rangle \quad \text{and} \quad
\lVert \nu_h(f') \rVert_2 \, \lVert \xi_h(f) \rVert_2 \le \zeta
\qquad \text{for all } f, f' \in \mathcal{F},
$$
that is, if the Bellman error matrix at step $h$ is $U V^{\mathsf T}$ for real matrices $U$ and
$V$ with rows indexed by $\mathcal{F}$ and $k$ columns, whose rows $\nu_h(f') = U_{f'}$ and
$\xi_h(f) = V_f$ satisfy the norm bound, with $\lVert \cdot \rVert_2$ the Euclidean norm of
$\mathbb{R}^k$.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable*
(Definition 5, Eq. (3))][jiang2016contextual],
stated there, with $k$ called the Bellman rank and steps $h \in [H]$ numbered $h + 1$ here, for
$\mathcal{F}$ a set of functions with values in $[0, 1]$ and the greedy policies $\pi_f$. -/
def HasBellmanFactorization [MeasurableSingletonClass X]
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ))
    (k : ℕ) (ζ : ℝ) : Prop :=
  ∀ h < H, ∃ (U V : Matrix 𝓕 (Fin k) ℝ), M.bellmanErrorMatrix pol 𝓕 h = U * Vᵀ ∧
    ∀ f' f, ‖WithLp.toLp 2 (U f')‖ * ‖WithLp.toLp 2 (V f)‖ ≤ ζ

/-- **Bellman rank of a contextual decision process and a class of value functions.** Let $M$ be
a model of a contextual decision process with horizon $H$ on contexts $\mathcal{X}$, whose
singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{F}$ be a set of value functions
$f : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$, each value function $f$ with a policy
$\pi_f$, any deterministic policy given as an argument (the source takes the greedy policy of
$f$), and $\zeta \in \mathbb{R}$. The Bellman rank with norm parameter $\zeta$ is the least
$k \in \mathbb{N}$ such that the process and $\mathcal{F}$ admit a Bellman factorization with
$k$ coordinates and norm parameter $\zeta$: for every step $h < H$, the matrix
$[\mathcal{E}(f, \pi_{f'}, h)]_{f', f \in \mathcal{F}}$ is
$[\langle \nu_h(f'), \xi_h(f) \rangle]_{f', f}$ for some
$\nu_h, \xi_h : \mathcal{F} \to \mathbb{R}^k$ with
$\lVert \nu_h(f') \rVert_2 \, \lVert \xi_h(f) \rVert_2 \le \zeta$. It lies in
$\mathbb{N} \cup \{\infty\}$ and is $\infty$ when no $k$ admits such a factorization.

Source: [N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, *Contextual
Decision Processes with Low Bellman Rank are PAC-Learnable*
(Definition 5)][jiang2016contextual],
stated there as a Bellman factorization with Bellman rank $k$, for $\mathcal{F}$ a set of
functions with values in $[0, 1]$ and the greedy policies $\pi_f$; the least such $k$ is taken
here. -/
noncomputable def bellmanRank [MeasurableSingletonClass X]
    (M : ContextualDecisionProcess X A level) (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ))
    (ζ : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : M.HasBellmanFactorization pol 𝓕 k ζ), (k : ℕ∞)

section Lemmas

variable [MeasurableSingletonClass X] (M : ContextualDecisionProcess X A level)
  (pol : (X → A → ℝ) → X → A) (𝓕 : Set (X → A → ℝ)) (ζ : ℝ)

-- Every Bellman factorization bounds the Bellman rank by its number of coordinates.
theorem bellmanRank_le {k : ℕ} (hk : M.HasBellmanFactorization pol 𝓕 k ζ) :
    M.bellmanRank pol 𝓕 ζ ≤ k :=
  iInf₂_le k hk

-- A factorization with bounded row norms extends by zero columns to any larger number of
-- columns, with the same row norms.
private theorem exists_factorization_of_le {m n : Type*} {B : Matrix m n ℝ} {β : ℝ} {k k' : ℕ}
    (hk : k ≤ k') (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ) (hB : B = U * Vᵀ)
    (hUV : ∀ i j, ‖WithLp.toLp 2 (U i)‖ * ‖WithLp.toLp 2 (V j)‖ ≤ β) :
    ∃ (U' : Matrix m (Fin k') ℝ) (V' : Matrix n (Fin k') ℝ), B = U' * V'ᵀ ∧
      ∀ i j, ‖WithLp.toLp 2 (U' i)‖ * ‖WithLp.toLp 2 (V' j)‖ ≤ β := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hnorm (u : Fin k → ℝ) :
      ‖WithLp.toLp 2 (Fin.append u (0 : Fin d → ℝ))‖ = ‖WithLp.toLp 2 u‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_add]
  refine ⟨Matrix.of fun i => Fin.append (U i) 0, Matrix.of fun j => Fin.append (V j) 0, ?_,
    fun i j => ?_⟩
  · subst hB
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_add, Function.swap]
  · change ‖WithLp.toLp 2 (Fin.append (U i) 0)‖ * ‖WithLp.toLp 2 (Fin.append (V j) 0)‖ ≤ β
    rw [hnorm, hnorm]
    exact hUV i j

/-- **Bellman rank as the supremum of the bounded-norm factorization ranks over the steps.** Let
$M$ be a model of a contextual decision process with horizon $H$ on contexts $\mathcal{X}$, whose
singletons are measurable, and actions $\mathcal{A}$, let $\mathcal{F}$ be a set of value functions
$f : \mathcal{X} \times \mathcal{A} \to \mathbb{R}$, each value function $f$ with a policy
$\pi_f$, any deterministic policy given as an argument, and $\zeta \in \mathbb{R}$. For a step
$h$, let $\rho_h \in \mathbb{N} \cup \{\infty\}$ be the least $k$ for which the Bellman error
matrix $[\mathcal{E}(f, \pi_{f'}, h)]_{f', f \in \mathcal{F}}$ is $U V^{\mathsf T}$ for real
matrices $U$ and $V$ with rows indexed by $\mathcal{F}$ and $k$ columns whose rows satisfy
$\lVert U_{f'} \rVert_2 \, \lVert V_f \rVert_2 \le \zeta$, and $\infty$ when there is no such
$k$. Then the Bellman rank of the process and $\mathcal{F}$ with norm parameter $\zeta$ is
$$
\sup_{0 \le h < H} \rho_h \in \mathbb{N} \cup \{\infty\},
$$
which is $0$ for $H = 0$.

Source: derived here. -/
theorem bellmanRank_eq_iSup_boundedFactorizationRank :
    M.bellmanRank pol 𝓕 ζ =
      ⨆ h : Fin H, (M.bellmanErrorMatrix pol 𝓕 h).boundedFactorizationRank ζ := by
  refine le_antisymm ?_ (iSup_le fun h => le_iInf₂ fun k hk => ?_)
  · rcases eq_top_or_lt_top (⨆ h : Fin H, (M.bellmanErrorMatrix pol 𝓕 h).boundedFactorizationRank ζ)
      with hR | hR
    · rw [hR]
      exact le_top
    obtain ⟨R, hR'⟩ := ENat.ne_top_iff_exists.mp hR.ne
    rw [← hR']
    refine M.bellmanRank_le pol 𝓕 ζ fun h hh => ?_
    have hle : (M.bellmanErrorMatrix pol 𝓕 h).boundedFactorizationRank ζ ≤ R := by
      rw [hR']
      exact le_iSup (fun h : Fin H => (M.bellmanErrorMatrix pol 𝓕 h).boundedFactorizationRank ζ)
        ⟨h, hh⟩
    obtain ⟨k, hk, U, V, hB, hUV⟩ :=
      Matrix.exists_of_boundedFactorizationRank_ne_top (ne_top_of_le_ne_top (by simp) hle)
    rw [hk, Nat.cast_le] at hle
    exact exists_factorization_of_le hle U V hB hUV
  · obtain ⟨U, V, hB, hUV⟩ := hk h h.isLt
    exact Matrix.boundedFactorizationRank_le U V hB hUV

-- With horizon `0` the factorization condition is vacuous, so the Bellman rank is `0`.
theorem bellmanRank_of_horizon_eq_zero (hH : H = 0) : M.bellmanRank pol 𝓕 ζ = 0 := by
  subst hH
  have h0 : M.HasBellmanFactorization pol 𝓕 0 ζ := fun h hh => absurd hh (Nat.not_lt_zero h)
  simpa using M.bellmanRank_le pol 𝓕 ζ h0

-- Before the last step, the average Bellman error in `M⋆` of the optimal action value `Q_{M'}`
-- of a model `M'` is the model-based average Bellman error `avgBellmanError` of `M'`.
theorem bellmanError_optActionValue
    (Mstar M' : ContextualDecisionProcess X A level) (π π' : X → A) {h : ℕ} (hh : h + 1 < H) :
    Mstar.bellmanError M'.optActionValue π π' h = avgBellmanError Mstar π π' M' h := by
  simp only [bellmanError, avgBellmanError, hh, ↓reduceIte]

end Lemmas

end ContextualDecisionProcess

end Cslib.Algorithms.Lean.MarkovDecision
