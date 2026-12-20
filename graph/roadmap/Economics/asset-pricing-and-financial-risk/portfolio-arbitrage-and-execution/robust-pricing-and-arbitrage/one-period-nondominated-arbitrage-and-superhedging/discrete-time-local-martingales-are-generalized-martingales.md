# Discrete-time local martingales are exactly the generalized martingales

Let $(\Omega, \mathcal F, P)$ be a probability space with a [filtration](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t \in \mathbb N_0}$, $\mathcal F_t \subseteq \mathcal F$, and let $d \ge 1$. Write $|\cdot|$ for the Euclidean norm on $\mathbb R^d$.

For a σ-field $\mathcal G \subseteq \mathcal F$ and a random variable $Y \ge 0$, not necessarily integrable, the *generalized conditional expectation* is

$$E[Y \mid \mathcal G] := \lim_{k \to \infty} E[Y \wedge k \mid \mathcal G],$$

with values in $[0, \infty]$, where $E[Y \wedge k \mid \mathcal G]$ is the [conditional expectation](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) of the bounded variable $Y \wedge k$. For a random vector $W$ in $\mathbb R^d$ with $E[|W| \mid \mathcal G] < \infty$ almost surely, it is $E[W \mid \mathcal G] := E[W^+ \mid \mathcal G] - E[W^- \mid \mathcal G]$, where $W^+$ and $W^-$ are the componentwise positive and negative parts. For a stopping time $\tau$ with values in $\mathbb N_0 \cup \{\infty\}$ and a process $S$, the stopped process is $S^\tau_t := S_{t \wedge \tau}$.

A process $S = (S_t)_{t \in \mathbb N_0}$ with values in $\mathbb R^d$, adapted to $(\mathcal F_t)$, is

- a *martingale* if $E|S_t| < \infty$ and $E[S_{t+1} \mid \mathcal F_t] = S_t$ almost surely for every $t \in \mathbb N_0$ (for $d = 1$ this is the usual [martingale](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md));
- a *local martingale* if there are stopping times $\tau_n$, $n \ge 1$, with values in $\mathbb N_0 \cup \{\infty\}$ and $\lim_{n \to \infty} \tau_n = \infty$, such that for every $n$ the process $(S^{\tau_n}_t \mathbf 1_{\{\tau_n > 0\}})_{t \in \mathbb N_0}$ is a martingale;
- a *generalized martingale* if $E[|S_{t+1}| \mid \mathcal F_t] < \infty$ and $E[S_{t+1} \mid \mathcal F_t] = S_t$ almost surely for every $t \in \mathbb N_0$.

Adaptedness, the Euclidean norm and the componentwise positive and negative parts are this page's choices; the source leaves them implicit.

Then $S$ is a local martingale if and only if it is a generalized martingale. In particular, a local martingale $S$ with $E|S_t| < \infty$ for every $t \in \mathbb N_0$ is a martingale.

## Remarks

The source's claims beyond the statement above. Integrability cannot be dropped from the last sentence (Example 2.3): take independent $U$, uniform on $[0, 1]$, and $\theta$ with $P[\theta = 1] = P[\theta = -1] = 1/2$, the filtration $\mathcal F_0$ trivial, $\mathcal F_1 = \sigma(U)$ and $\mathcal F_t = \sigma(U, \theta)$ for $t \ge 2$, and $S_t := (\theta / U) \mathbf 1_{\{t \ge 2\}}$. Then $S$ is a local martingale, localized by $\tau_n := 1$ on $\{1/U > n\}$ and $\tau_n := \infty$ on $\{1/U \le n\}$, and a generalized martingale, but $E|S_2| = E[1/U] = \infty$, so $S$ is not a martingale.

## Depends on

- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Martingales, submartingales and supermartingales](../../../../../Probability/martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Taking out what is known](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)

## Sources

- V. Prokaj and J. Ruf, "Local martingales in discrete time", *Electronic Communications in Probability*, 2018, <https://doi.org/10.1214/18-ECP133> (not read; unverified). Accepted version: arXiv:1701.04025v2, <https://arxiv.org/abs/1701.04025v2>, Section 2: the generalized conditional expectation and Definition 2.1 (p. 2); Proposition 2.2, that every local martingale is a generalized martingale (p. 2), with its proof and the remarks after it, which state the reverse implication and the corollary for integrable local martingales (p. 3); Example 2.3 (p. 3). The arXiv version states that its final version was accepted by *Electronic Communications in Probability* on 22 April 2018 (p. 1).
