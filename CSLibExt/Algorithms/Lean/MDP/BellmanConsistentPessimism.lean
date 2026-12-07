/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.StochasticQBellman

/-!
# Bellman-consistent pessimism

Bellman-consistent pessimism (Xie, Cheng, Jiang, Mineiro and Agarwal, 2021, Section 3) is an
offline policy-optimization rule. It takes a finite set `pols` of stochastic policies
`StochasticPolicy S A` over a finite set of actions, a finite nonempty set `F` of functions
`S × A → ℝ` (with the proof `hF` that it is nonempty), a discount `γ`, an initial state `s₀`, a
threshold `ε` and a dataset `D : Fin n → S × A × ℝ × S` of `n` tuples `D i = (sᵢ, aᵢ, rᵢ, s'ᵢ)`.
Writing `f(s', π) = ∑ a', π(a' | s') f(s', a')` (`π.expect f s'`), it uses:

* the empirical squared loss `𝓛(f', f, π; D) = n⁻¹ ∑ᵢ (f'(sᵢ, aᵢ) - rᵢ - γ f(s'ᵢ, π))²`
  (`BellmanConsistentPessimism.loss`);
* the empirical Bellman error `𝓔(f, π; D) = 𝓛(f, f, π; D) - min_{f' ∈ F} 𝓛(f', f, π; D)`
  (`BellmanConsistentPessimism.bellmanError`);
* the version space `F_{π,ε} = {f ∈ F | 𝓔(f, π; D) ≤ ε}` of a policy `π`
  (`BellmanConsistentPessimism.versionSpace`);

and it returns a policy `π̂ ∈ argmax_{π ∈ pols} min_{f ∈ F_{π,ε}} f(s₀, π)`. Its analysis uses
minimizers `f_{π,min}` and maximizers `f_{π,max}` of `f ↦ f(s₀, π)` over `F_{π,ε}`, and the width
`Δf_π = f_{π,max} - f_{π,min}`.

## Main definitions

* `IsBellmanConsistentPessimism γ s₀ pols F hF D ε π̂ fmin fmax`: the policy `π̂` is an output of
  the rule, and for every `π ∈ pols` the functions `fmin π` and `fmax π` minimize and maximize
  `f ↦ f(s₀, π)` over `F_{π,ε}`.

## Main results

* `exists_isBellmanConsistentPessimism_iff`: for any `γ`, `s₀`, `ε` and dataset, the rule has an
  output, with minimizers and maximizers, if and only if `pols` is nonempty and every version
  space `F_{π,ε}`, `π ∈ pols`, is nonempty.
* `IsBellmanConsistentPessimism.expect_fmin_le_and_sub_le_width`: for a Markov decision process
  with finitely many states, transition probabilities and the rule's discount `γ`, with
  `0 ≤ γ < 1`, if the action value `Q^π` lies in `F_{π,ε}` for every `π ∈ pols`, then for every
  `π ∈ pols` the pessimistic value `f_{π,min}(s₀, π)` is at most the value `J(π) = V^π(s₀)`, and
  the regret `J(π) - J(π̂)` of an output `π̂` is at most the width `Δf_π(s₀, π)`.

## Other results

`bellmanError_nonneg` shows `0 ≤ 𝓔(f, π; D)` for `f ∈ F`, and `exists_mem_loss_eq_inf'` that
the minimum in `𝓔` is attained. For a run and `π ∈ pols`,
`IsBellmanConsistentPessimism.expect_fmin_eq_inf'` and
`IsBellmanConsistentPessimism.expect_fmax_eq_sup'` show that `f_{π,min}(s₀, π)` and
`f_{π,max}(s₀, π)` are the minimum and the maximum of `f(s₀, π)` over `F_{π,ε}`, so that they and
the width `Δf_π(s₀, π)` do not depend on which minimizer and maximizer are chosen. For a Markov
decision process with finitely many states, transition probabilities and `0 ≤ γ < 1`,
`inf'_versionSpace_le_stochValue` bounds that minimum by `J(π)` whenever `Q^π ∈ F_{π,ε}`, with no
output involved.

## Implementation notes

* The source writes `argmax` and `argmin`. The predicate admits every maximizer and every
  minimizer: it breaks no tie. It holds only when every version space of a policy in `pols` is
  nonempty, as `fmin π ∈ F_{π,ε}`; the source does not discuss an empty version space.
* The dataset is any function `Fin n → S × A × ℝ × S`: neither the rewards nor the next states
  need come from a Markov decision process, and for `n = 0` the sum in `𝓛` is empty, so `𝓛 = 0`.
  The definitions need neither finitely many states nor values of `F` in `[0, V_max]`.
* `𝓔(f, π; D)` is defined for every function `f`, not only for `f ∈ F`; the version spaces only
  use it on `F`.
* The value `J(π)` is `stochValue M γ hM hγ0 hγ1 π s₀`. Here `stochValue` is the unique solution
  of the Bellman consistency equation, which `tendsto_mrpValue` identifies with the discounted sum
  of expected rewards, and the action value `Q^π` is
  `Function.uncurry (stochQValue hM hγ0 hγ1 π)`.

## References

* T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for
  Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34
  (NeurIPS 2021), arXiv:2106.06926v6: Section 2 (the setting), Section 3 (Eqs. (3.1) and (3.2),
  the definitions of `f_{π,min}`, `f_{π,max}` and `Δf_π`, and the remark after them) and
  Appendix B.1 (Lemmas B.2 and B.3 and the end of the proof of Theorem 3.1).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset

variable {S A : Type*}

namespace BellmanConsistentPessimism

variable [Fintype A] {n : ℕ}

-- The empirical squared loss `𝓛(f', f, π; D) = n⁻¹ ∑ᵢ (f'(sᵢ, aᵢ) - rᵢ - γ f(s'ᵢ, π))²` of `f'`
-- against the targets `rᵢ + γ f(s'ᵢ, π)` of the dataset `D i = (sᵢ, aᵢ, rᵢ, s'ᵢ)`.
noncomputable def loss (γ : ℝ) (D : Fin n → S × A × ℝ × S) (f' f : S × A → ℝ)
    (π : StochasticPolicy S A) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (f' ((D i).1, (D i).2.1) - (D i).2.2.1 - γ * π.expect f (D i).2.2.2) ^ 2

-- The empirical Bellman error `𝓔(f, π; D) = 𝓛(f, f, π; D) - min_{f' ∈ F} 𝓛(f', f, π; D)`.
noncomputable def bellmanError (γ : ℝ) (D : Fin n → S × A × ℝ × S) (F : Finset (S × A → ℝ))
    (hF : F.Nonempty) (f : S × A → ℝ) (π : StochasticPolicy S A) : ℝ :=
  loss γ D f f π - F.inf' hF fun f' => loss γ D f' f π

-- The version space `F_{π,ε} = {f ∈ F | 𝓔(f, π; D) ≤ ε}` of the policy `π`.
noncomputable def versionSpace (γ : ℝ) (D : Fin n → S × A × ℝ × S) (F : Finset (S × A → ℝ))
    (hF : F.Nonempty) (ε : ℝ) (π : StochasticPolicy S A) : Finset (S × A → ℝ) :=
  {f ∈ F | bellmanError γ D F hF f π ≤ ε}

variable {γ ε : ℝ} {D : Fin n → S × A × ℝ × S} {F : Finset (S × A → ℝ)} {hF : F.Nonempty}

@[simp]
theorem mem_versionSpace {π : StochasticPolicy S A} {f : S × A → ℝ} :
    f ∈ versionSpace γ D F hF ε π ↔ f ∈ F ∧ bellmanError γ D F hF f π ≤ ε :=
  Finset.mem_filter

theorem loss_nonneg (f' f : S × A → ℝ) (π : StochasticPolicy S A) : 0 ≤ loss γ D f' f π :=
  mul_nonneg (inv_nonneg.2 n.cast_nonneg) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

-- The minimum in the empirical Bellman error is attained.
theorem exists_mem_loss_eq_inf' (f : S × A → ℝ) (π : StochasticPolicy S A) :
    ∃ f' ∈ F, loss γ D f' f π = F.inf' hF fun g => loss γ D g f π := by
  obtain ⟨f', hf', h⟩ := F.exists_mem_eq_inf' hF fun g => loss γ D g f π
  exact ⟨f', hf', h.symm⟩

-- The empirical Bellman error of a function of the class is nonnegative.
theorem bellmanError_nonneg {f : S × A → ℝ} (hf : f ∈ F) (π : StochasticPolicy S A) :
    0 ≤ bellmanError γ D F hF f π :=
  sub_nonneg.2 (F.inf'_le (fun g => loss γ D g f π) hf)

end BellmanConsistentPessimism

open BellmanConsistentPessimism

/-- **Runs of Bellman-consistent pessimism.** Let $S$ be a set of states, $A$ a finite set of
actions, $\gamma$ and $\varepsilon$ real numbers, $s_0 \in S$, $\Pi$ a finite set of stochastic
policies, $\mathcal{F}$ a finite nonempty set of functions $S \times A \to \mathbb{R}$, and
$\mathcal{D} = ((s_i, a_i, r_i, s'_i))_{i < n}$ a dataset of $n$ tuples in
$S \times A \times \mathbb{R} \times S$. For $f : S \times A \to \mathbb{R}$ and a policy $\pi$
write $f(s', \pi) = \sum_{a' \in A} \pi(a' \mid s')\, f(s', a')$. The empirical squared loss and
the empirical Bellman error are

$$
\mathcal{L}(f', f, \pi; \mathcal{D}) = \frac{1}{n} \sum_{i < n}
  \big(f'(s_i, a_i) - r_i - \gamma f(s'_i, \pi)\big)^2,
\qquad
\mathcal{E}(f, \pi; \mathcal{D}) = \mathcal{L}(f, f, \pi; \mathcal{D}) -
  \min_{f' \in \mathcal{F}} \mathcal{L}(f', f, \pi; \mathcal{D}),
$$

where the sum is empty and $\mathcal{L} = 0$ for the empty dataset, $n = 0$. The version space of
$\pi$ is $\mathcal{F}_{\pi,\varepsilon} = \{f \in \mathcal{F} : \mathcal{E}(f, \pi; \mathcal{D})
\le \varepsilon\}$. A policy $\hat\pi$ and two maps $\pi \mapsto f_{\pi,\min}$ and
$\pi \mapsto f_{\pi,\max}$ from policies to functions $S \times A \to \mathbb{R}$ form a run of
Bellman-consistent pessimism when $\hat\pi \in \Pi$; for every $\pi \in \Pi$, $f_{\pi,\min}$ and
$f_{\pi,\max}$ lie in $\mathcal{F}_{\pi,\varepsilon}$ and respectively minimize and maximize
$f \mapsto f(s_0, \pi)$ over $\mathcal{F}_{\pi,\varepsilon}$; and $\hat\pi$ maximizes over
$\pi \in \Pi$ the pessimistic value $f_{\pi,\min}(s_0, \pi)$, the minimum of $f(s_0, \pi)$ over
$\mathcal{F}_{\pi,\varepsilon}$:

$$
\hat\pi \in \operatorname*{arg\,max}_{\pi \in \Pi}\ \min_{f \in \mathcal{F}_{\pi,\varepsilon}}
  f(s_0, \pi),
\qquad
f_{\pi,\min} \in \operatorname*{arg\,min}_{f \in \mathcal{F}_{\pi,\varepsilon}} f(s_0, \pi),
\qquad
f_{\pi,\max} \in \operatorname*{arg\,max}_{f \in \mathcal{F}_{\pi,\varepsilon}} f(s_0, \pi).
$$

Every maximizer and every minimizer may be chosen: no tie is broken, and the values of the two
maps at policies outside $\Pi$ play no role. The width of the version space of $\pi$ is
$\Delta f_\pi = f_{\pi,\max} - f_{\pi,\min}$.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34
(NeurIPS 2021), arXiv:2106.06926v6, Section 3, Eqs. (3.1) and (3.2) and the definitions of
$f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$ after them, which write argmax and argmin and do
not say how ties are broken or what happens when a version space is empty. The setting of its
Section 2 has finitely many states and actions, finite classes $\Pi$ and $\mathcal{F}$, rewards in
$[0, R_{\max}]$, $\gamma \in [0, 1)$, functions of $\mathcal{F}$ with values in
$[0, V_{\max}]$ and data of $n$ independent tuples with $r_i = R(s_i, a_i)$. -/
structure IsBellmanConsistentPessimism [Fintype A] {n : ℕ} (γ : ℝ) (s₀ : S)
    (pols : Finset (StochasticPolicy S A)) (F : Finset (S × A → ℝ)) (hF : F.Nonempty)
    (D : Fin n → S × A × ℝ × S) (ε : ℝ) (πhat : StochasticPolicy S A)
    (fmin fmax : StochasticPolicy S A → S × A → ℝ) : Prop where
  /-- The output is one of the policies of `pols`. -/
  output_mem : πhat ∈ pols
  /-- For every `π ∈ pols`, `fmin π` lies in the version space of `π`. -/
  fmin_mem : ∀ π ∈ pols, fmin π ∈ versionSpace γ D F hF ε π
  /-- For every `π ∈ pols`, `fmin π` minimizes `f ↦ f(s₀, π)` over the version space of `π`. -/
  fmin_le : ∀ π ∈ pols, ∀ f ∈ versionSpace γ D F hF ε π, π.expect (fmin π) s₀ ≤ π.expect f s₀
  /-- For every `π ∈ pols`, `fmax π` lies in the version space of `π`. -/
  fmax_mem : ∀ π ∈ pols, fmax π ∈ versionSpace γ D F hF ε π
  /-- For every `π ∈ pols`, `fmax π` maximizes `f ↦ f(s₀, π)` over the version space of `π`. -/
  le_fmax : ∀ π ∈ pols, ∀ f ∈ versionSpace γ D F hF ε π, π.expect f s₀ ≤ π.expect (fmax π) s₀
  /-- The output maximizes the pessimistic value `(fmin π)(s₀, π)` over the policies `π ∈ pols`. -/
  le_output : ∀ π ∈ pols, π.expect (fmin π) s₀ ≤ πhat.expect (fmin πhat) s₀

section Attained

variable [Fintype A] {n : ℕ} {γ ε : ℝ} {s₀ : S} {pols : Finset (StochasticPolicy S A)}
  {F : Finset (S × A → ℝ)} {hF : F.Nonempty} {D : Fin n → S × A × ℝ × S}

/-- **Bellman-consistent pessimism has a run iff its policy class and version spaces are nonempty.**
Let $S$ be a set of states, $A$ a finite set of actions, $\gamma$ and $\varepsilon$ real numbers,
$s_0 \in S$, $\Pi$ a finite set of stochastic policies, $\mathcal{F}$ a finite nonempty set of
functions $S \times A \to \mathbb{R}$ and $\mathcal{D}$ a dataset of $n$ tuples in
$S \times A \times \mathbb{R} \times S$, with the version spaces $\mathcal{F}_{\pi,\varepsilon}$
of `IsBellmanConsistentPessimism`. There are a policy $\hat\pi$ and maps
$\pi \mapsto f_{\pi,\min}$ and $\pi \mapsto f_{\pi,\max}$ forming a run of Bellman-consistent
pessimism if and only if $\Pi$ is nonempty and $\mathcal{F}_{\pi,\varepsilon}$ is nonempty for
every $\pi \in \Pi$. So the maximum over $\Pi$ of the pessimistic value and the minimum and the
maximum of $f \mapsto f(s_0, \pi)$ over each $\mathcal{F}_{\pi,\varepsilon}$, $\pi \in \Pi$,
which define the rule, are attained whenever $\Pi$ and these version spaces are nonempty.

Source: derived here. T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal,
*Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information
Processing Systems 34 (NeurIPS 2021), arXiv:2106.06926v6, define the output by Eq. (3.2) and
$f_{\pi,\min}$ and $f_{\pi,\max}$ after it (Section 3), by argmax and argmin over the finite
classes of Section 2, without discussing an empty version space. -/
theorem exists_isBellmanConsistentPessimism_iff :
    (∃ πhat fmin fmax, IsBellmanConsistentPessimism γ s₀ pols F hF D ε πhat fmin fmax) ↔
      pols.Nonempty ∧ ∀ π ∈ pols, (versionSpace γ D F hF ε π).Nonempty := by
  constructor
  · rintro ⟨πhat, fmin, fmax, h⟩
    exact ⟨⟨πhat, h.output_mem⟩, fun π hπ => ⟨fmin π, h.fmin_mem π hπ⟩⟩
  · rintro ⟨hpols, hV⟩
    have hmin : ∀ π, ∃ f, π ∈ pols → f ∈ versionSpace γ D F hF ε π ∧
        ∀ g ∈ versionSpace γ D F hF ε π, π.expect f s₀ ≤ π.expect g s₀ := by
      intro π
      by_cases hπ : π ∈ pols
      · obtain ⟨f, hf, hle⟩ :=
          (versionSpace γ D F hF ε π).exists_min_image (fun f => π.expect f s₀) (hV π hπ)
        exact ⟨f, fun _ => ⟨hf, hle⟩⟩
      · exact ⟨0, fun h => absurd h hπ⟩
    have hmax : ∀ π, ∃ f, π ∈ pols → f ∈ versionSpace γ D F hF ε π ∧
        ∀ g ∈ versionSpace γ D F hF ε π, π.expect g s₀ ≤ π.expect f s₀ := by
      intro π
      by_cases hπ : π ∈ pols
      · obtain ⟨f, hf, hle⟩ :=
          (versionSpace γ D F hF ε π).exists_max_image (fun f => π.expect f s₀) (hV π hπ)
        exact ⟨f, fun _ => ⟨hf, hle⟩⟩
      · exact ⟨0, fun h => absurd h hπ⟩
    choose fmin hfmin using hmin
    choose fmax hfmax using hmax
    obtain ⟨πhat, hπhat, hle⟩ := pols.exists_max_image (fun π => π.expect (fmin π) s₀) hpols
    exact ⟨πhat, fmin, fmax, hπhat, fun π hπ => (hfmin π hπ).1, fun π hπ => (hfmin π hπ).2,
      fun π hπ => (hfmax π hπ).1, fun π hπ => (hfmax π hπ).2, hle⟩

namespace IsBellmanConsistentPessimism

variable {πhat : StochasticPolicy S A} {fmin fmax : StochasticPolicy S A → S × A → ℝ}

-- For a run and `π ∈ pols`, the pessimistic value `(fmin π)(s₀, π)` is the minimum of
-- `f(s₀, π)` over the version space of `π`.
theorem expect_fmin_eq_inf'
    (h : IsBellmanConsistentPessimism γ s₀ pols F hF D ε πhat fmin fmax)
    {π : StochasticPolicy S A} (hπ : π ∈ pols) :
    π.expect (fmin π) s₀ =
      (versionSpace γ D F hF ε π).inf' ⟨fmin π, h.fmin_mem π hπ⟩ fun f => π.expect f s₀ :=
  le_antisymm (Finset.le_inf' _ _ fun f hf => h.fmin_le π hπ f hf)
    (Finset.inf'_le (fun f => π.expect f s₀) (h.fmin_mem π hπ))

-- For a run and `π ∈ pols`, `(fmax π)(s₀, π)` is the maximum of `f(s₀, π)` over the version
-- space of `π`.
theorem expect_fmax_eq_sup'
    (h : IsBellmanConsistentPessimism γ s₀ pols F hF D ε πhat fmin fmax)
    {π : StochasticPolicy S A} (hπ : π ∈ pols) :
    π.expect (fmax π) s₀ =
      (versionSpace γ D F hF ε π).sup' ⟨fmax π, h.fmax_mem π hπ⟩ fun f => π.expect f s₀ :=
  le_antisymm (Finset.le_sup' (fun f => π.expect f s₀) (h.fmax_mem π hπ))
    (Finset.sup'_le _ _ fun f hf => h.le_fmax π hπ f hf)

end IsBellmanConsistentPessimism

end Attained

section Regret

-- The policy average of a difference is the difference of the policy averages.
private theorem expect_sub [Fintype A] (π : StochasticPolicy S A) (f g : S × A → ℝ) (s : S) :
    π.expect (f - g) s = π.expect f s - π.expect g s := by
  simp only [StochasticPolicy.expect, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

variable [Fintype S] [DecidableEq S] [Fintype A]

-- `Q^π(s, π) = V^π(s)`: the policy average of the action value is the value (`stochValue_eq`
-- read backwards).
private theorem expect_uncurry_stochQValue {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A) (s : S) :
    π.expect (Function.uncurry (stochQValue hM hγ0 hγ1 π)) s = stochValue M γ hM hγ0 hγ1 π s := by
  rw [StochasticPolicy.expect, stochValue_eq hM hγ0 hγ1 π s]
  rfl

variable {n : ℕ} {M : MDP S A ℝ} {γ ε : ℝ} {s₀ : S} {pols : Finset (StochasticPolicy S A)}
  {F : Finset (S × A → ℝ)} {hF : F.Nonempty} {D : Fin n → S × A × ℝ × S}
  {πhat : StochasticPolicy S A} {fmin fmax : StochasticPolicy S A → S × A → ℝ}

-- The minimum of `f(s₀, π)` over the version space of `π` is at most `J(π)` when `Q^π` lies in
-- that version space.
theorem inf'_versionSpace_le_stochValue (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : StochasticPolicy S A}
    (hQ : Function.uncurry (stochQValue hM hγ0 hγ1 π) ∈ versionSpace γ D F hF ε π) :
    (versionSpace γ D F hF ε π).inf' ⟨_, hQ⟩ (fun f => π.expect f s₀) ≤
      stochValue M γ hM hγ0 hγ1 π s₀ :=
  (Finset.inf'_le (fun f => π.expect f s₀) hQ).trans_eq
    (expect_uncurry_stochQValue hM hγ0 hγ1 π s₀)

/-- **Bellman-consistent pessimism bounds values from below and regret by the width.** Let $M$
be a Markov decision process with finitely many states $S$ and actions $A$, real rewards
$R(s, a)$ and transition probabilities $P(s' \mid s, a)$, and let $0 \le \gamma < 1$. For a
stochastic policy $\pi$ let $V^\pi$ be its value, the unique solution of
$V^\pi(s) = \sum_a \pi(a \mid s) \big(R(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')\big)$,
let $Q^\pi(s, a) = R(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')$ be its action value, and
let $J(\pi) = V^\pi(s_0)$ be its value at a state $s_0$, its expected discounted return from
$s_0$: `tendsto_mrpValue` writes $V^\pi$ as the sum of the series
$\sum_{t \ge 0} \gamma^t (P^\pi)^t r^\pi$, where $P^\pi$ is the transition matrix and $r^\pi$
the expected reward of $\pi$. Let $\hat\pi$ and the maps $\pi \mapsto f_{\pi,\min}$ and
$\pi \mapsto f_{\pi,\max}$ form a run of Bellman-consistent pessimism
(`IsBellmanConsistentPessimism`) with this $\gamma$ and $s_0$, a finite set $\Pi$ of
stochastic policies, a finite nonempty set $\mathcal{F}$ of functions $S \times A \to \mathbb{R}$,
a dataset $\mathcal{D}$ of $n$ tuples in $S \times A \times \mathbb{R} \times S$ and a threshold
$\varepsilon$. If $Q^\pi \in \mathcal{F}_{\pi,\varepsilon}$ for every $\pi \in \Pi$, then for
every $\pi \in \Pi$

$$
f_{\pi,\min}(s_0, \pi) \le J(\pi)
\qquad\text{and}\qquad
J(\pi) - J(\hat\pi) \le \Delta f_\pi(s_0, \pi),
$$

where $f(s_0, \pi) = \sum_a \pi(a \mid s_0)\, f(s_0, a)$, the pessimistic value
$f_{\pi,\min}(s_0, \pi)$ is the minimum of $f(s_0, \pi)$ over $\mathcal{F}_{\pi,\varepsilon}$, and
$\Delta f_\pi = f_{\pi,\max} - f_{\pi,\min}$ is the width of $\mathcal{F}_{\pi,\varepsilon}$.

Source: T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism
for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34
(NeurIPS 2021), arXiv:2106.06926v6. Section 3 states both clauses: its opening describes the rule
as computing a lower bound on the value of each policy, and the paragraph after the definitions of
$f_{\pi,\min}$, $f_{\pi,\max}$ and $\Delta f_\pi$ states that if $Q^\pi$ lies in
$\mathcal{F}_{\pi,\varepsilon}$ for all $\pi \in \Pi$, then $\Delta f_\pi(s_0, \pi)$ bounds the
regret $J(\pi) - J(\hat\pi)$ against every $\pi$, by an easy argument of its analysis.
Appendix B.1 writes that argument out at the threshold $\varepsilon_r$, with the best
approximation $f_\pi$ of $Q^\pi$ in $\mathcal{F}$ in each version space and the realizability
error $\varepsilon_{\mathcal{F}}$ of its Assumption 1: Lemma B.2 bounds
$\min_{f \in \mathcal{F}_{\pi,\varepsilon_r}} f(s_0, \pi)$ by
$J(\pi) + \sqrt{\varepsilon_{\mathcal{F}}}/(1 - \gamma)$, after which the source calls the
optimization objective a valid lower bound of $J(\pi)$; Lemma B.3 is the matching bound
$\max_{f \in \mathcal{F}_{\pi,\varepsilon_r}} f(s_0, \pi) \ge
J(\pi) - \sqrt{\varepsilon_{\mathcal{F}}}/(1 - \gamma)$; and the end of the proof of
Theorem 3.1 gives
$J(\pi) - J(\hat\pi) \le f_{\pi,\max}(s_0, \pi) - f_{\pi,\min}(s_0, \pi) +
2\sqrt{\varepsilon_{\mathcal{F}}}/(1 - \gamma)$. This theorem is that argument with $Q^\pi$
itself in every version space, so that no term in $\varepsilon_{\mathcal{F}}$ remains. The
source's $J(\pi)$ is the expected discounted return of $\pi$ from $s_0$. -/
theorem IsBellmanConsistentPessimism.expect_fmin_le_and_sub_le_width (hM : M.Stochastic)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h : IsBellmanConsistentPessimism γ s₀ pols F hF D ε πhat fmin fmax)
    (hQ : ∀ π ∈ pols, Function.uncurry (stochQValue hM hγ0 hγ1 π) ∈ versionSpace γ D F hF ε π)
    {π : StochasticPolicy S A} (hπ : π ∈ pols) :
    π.expect (fmin π) s₀ ≤ stochValue M γ hM hγ0 hγ1 π s₀ ∧
      stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M γ hM hγ0 hγ1 πhat s₀ ≤
        π.expect (fmax π - fmin π) s₀ := by
  have hlow := h.fmin_le π hπ _ (hQ π hπ)
  have hhigh := h.le_fmax π hπ _ (hQ π hπ)
  have hout := h.fmin_le πhat h.output_mem _ (hQ πhat h.output_mem)
  have hmax := h.le_output π hπ
  rw [expect_uncurry_stochQValue] at hlow hhigh hout
  rw [expect_sub]
  exact ⟨hlow, by linarith⟩

end Regret

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
