# Logarithmic front lag for Fisher-KPP equations in stationary ergodic random media

For the Fisher–KPP equation with a stationary random reaction rate, the front is known to lag at most logarithmically behind the front of its linearization, the parabolic Anderson model. It is open whether this lag, divided by $\log t$, converges to a deterministic constant, and what the sharp prefactor is.

**Model.** Let $\xi=(\xi(x))_{x\in\mathbb{R}}$ be a stationary random field satisfying the standing assumptions of Drewitz and Schmitz (in particular $0<\mathrm{ei}\le\xi(x)\le\mathrm{es}<\infty$ for all $x$ and their exponential spatial mixing condition). Consider the randomized Fisher–KPP equation and the parabolic Anderson model

$$\partial_t w=\tfrac12\partial_x^2w+\xi(x)\,w(1-w),\qquad \partial_t u=\tfrac12\partial_x^2u+\xi(x)\,u,$$

both with initial condition $\mathbf{1}_{(-\infty,0]}$. For $\varepsilon\in(0,1)$ and $t>0$ let $m^\varepsilon(t)=\sup\{x\in\mathbb{R}:w(t,x)\ge\varepsilon\}$ and $\overline{m}^\varepsilon(t)=\sup\{x\in\mathbb{R}:u(t,x)\ge\varepsilon\}$.

**Benchmark.** For $\xi\equiv 1$ one has $m^\varepsilon(t)=\sqrt2\,t-\tfrac{3}{2\sqrt2}\log t+O(1)$ (Bramson) and $\overline{m}^\varepsilon(t)=\sqrt2\,t-\tfrac{1}{2\sqrt2}\log t+O(1)$, so the lag is $\tfrac{1}{\sqrt2}\log t+O(1)$.

**Velocities.** Let $\Lambda(v)=\lim_{t\to\infty}\frac1t\log u(t,vt)$ be the almost surely deterministic Lyapunov exponent of the parabolic Anderson model, let $v_0>0$ be its unique zero (the common speed of both fronts), and let $v_c$ be the critical velocity of Drewitz and Schmitz (their Lemma 2.4(d)), defined through the limiting logarithmic moment generating function $L$ of the medium as $v_c=1/L'(0-)$ with $1/(+\infty)=0$. Their upper bound is proved under the condition $v_0>v_c$, called (VEL).

**Question.** Under the standing assumptions and (VEL), and for each fixed $\varepsilon\in(0,1)$, does $(\overline{m}^\varepsilon(t)-m^\varepsilon(t))/\log t$ converge almost surely to a deterministic constant $\kappa^*\in[0,\infty)$, and if so what is $\kappa^*$ in terms of the law of $\xi$?

## What would settle it

A proof of almost sure convergence with an explicit $\kappa^*$, matching upper and lower bounds; or a medium satisfying the assumptions for which the ratio has no deterministic limit.

## Status

Status (as of 2026-12-12): Open problem as posed by Drewitz and Schmitz (2022, Section 1.7 of arXiv:2102.01047v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Drewitz and Schmitz prove that the randomized Fisher–KPP front lags at most logarithmically behind the parabolic Anderson front, and write that their "methods are currently too coarse for identifying a sharp prefactor", calling it "a natural question whether the logarithmic upper bound we derive captures the correct order at least". Černý, Drewitz and Schmitz give a partial affirmative answer on the order: there exist potentials $\xi$ satisfying the standing assumptions for which, along a sequence of times $t_n\to\infty$, the lag is at least a positive constant times $\log t_n$ (their Theorem 2.3). For the homogeneous case, the logarithmic correction is due to Bramson, with a short PDE proof by Hamel, Nolen, Roquejoffre and Ryzhik; the existing page [the minimal speed is the least Fisher–KPP front speed](is-least-front-speeds.md) states the homogeneous speed.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the random field with the stated bounds and mixing condition, the randomized Fisher–KPP equation and the parabolic Anderson model with Heaviside initial data, and the level-$\varepsilon$ front positions. The yes/no core is `∃ κ : ℝ, ∀ᵐ ξ, Tendsto (fun t => (mbar ξ t - m ξ t) / log t) atTop (𝓝 κ)`; identifying `κ` is a further statement.

## Sources

- A. Drewitz and L. Schmitz, *Invariance principles and log-distance of F-KPP fronts in a random medium*, Archive for Rational Mechanics and Analysis 246 (2022), 877–955; Section 1.7 and Theorem 1.4 in arXiv:2102.01047v1. <https://doi.org/10.1007/s00205-022-01824-x>
- J. Černý, A. Drewitz and L. Schmitz, *(Un-)bounded transition fronts for the parabolic Anderson model and the randomized F-KPP equation*, The Annals of Applied Probability 33 (2023), 2342–2373; Theorem 2.3 in arXiv:2102.01049v1. <https://doi.org/10.1214/22-aap1869>
- M. Bramson, *Convergence of solutions of the Kolmogorov equation to travelling waves*, Memoirs of the American Mathematical Society 44, no. 285 (1983). <https://doi.org/10.1090/memo/0285>
- F. Hamel, J. Nolen, J.-M. Roquejoffre and L. Ryzhik, *A short proof of the logarithmic Bramson correction in Fisher–KPP equations*, Networks and Heterogeneous Media 8 (2013), 275–289. <https://doi.org/10.3934/nhm.2013.8.275>
