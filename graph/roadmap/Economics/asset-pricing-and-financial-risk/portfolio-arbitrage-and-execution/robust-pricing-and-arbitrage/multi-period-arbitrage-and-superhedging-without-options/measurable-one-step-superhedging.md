# Measurable one-step superhedging

In a [nondominated discrete-time market](../robust-ftap-and-superhedging/nondominated-discrete-time-market.md) with stocks only (no options, $e = 0$), for $t \in \{0, \dots, T-1\}$ and $\omega \in \Omega_t$ write $\mathrm{NA}(\mathcal P_t(\omega))$ for the no-arbitrage condition of the one-period market with price increment $\Delta S_{t+1}(\omega, \cdot) = S_{t+1}(\omega, \cdot) - S_t(\omega)$ on $\Omega_1$ under $\mathcal P_t(\omega)$, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). Let $\mathcal Q_t(\omega)$ be the set of martingale measures of that one-period market, as on the page on [measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md). Assume $\mathrm{NA}(\mathcal P)$ and let $f : \Omega_t \times \Omega_1 \to [-\infty, \infty]$ be [upper semianalytic](../../../../../MeasureTheory/measures/semianalytic-functions/upper-semianalytic-functions.md). Then

$$\mathcal E_t(f)(\omega) := \sup_{Q \in \mathcal Q_t(\omega)} E_Q[f(\omega, \cdot)], \qquad \omega \in \Omega_t,$$

defines an upper semianalytic function $\mathcal E_t(f) : \Omega_t \to [-\infty, \infty]$, where $E_Q[g] = E_Q[g^+] - E_Q[g^-]$ with $\infty - \infty = -\infty$ and $\sup \emptyset = -\infty$. Moreover, there is a [universally measurable](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md) $y : \Omega_t \to \mathbb R^d$ such that

$$\mathcal E_t(f)(\omega) + y(\omega) \cdot \Delta S_{t+1}(\omega, \cdot) \ge f(\omega, \cdot) \quad \mathcal P_t(\omega)\text{-quasi surely}$$

for every $\omega \in \Omega_t$ such that $\mathrm{NA}(\mathcal P_t(\omega))$ holds and $f(\omega, \cdot) > -\infty$ $\mathcal P_t(\omega)$-quasi surely. When $\mathcal Q_t(\omega)$ is empty, which can happen only where $\mathrm{NA}(\mathcal P_t(\omega))$ fails, this page uses the convention $\sup \emptyset = -\infty$.

## Depends on

- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Upper semianalytic functions](../../../../../MeasureTheory/measures/semianalytic-functions/upper-semianalytic-functions.md)
- [Universal σ-algebra and universally measurable maps](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/universal-sigma-algebra.md)

## Proof depends on

- [Borel measurability of a stochastic kernel from a generating class](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-measurability-of-stochastic-kernels.md)
- [Integrating a lower semianalytic function against a stochastic kernel](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/integration-of-lower-semianalytic-functions.md)
- [Projection theorem for semianalytic functions](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/projection-theorem-for-semianalytic-functions.md)
- [Measurable selection of one-period martingale measures](../quasi-sure-supports-and-measurable-martingale-measures/measurable-martingale-measure-selection.md)
- [Superhedging duality in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-superhedging-duality.md)
- [Fundamental theorem in one-period nondominated markets](../one-period-nondominated-arbitrage-and-superhedging/one-period-fundamental-theorem.md)
- [Martingale measures with an integrable weight](martingale-measures-with-an-integrable-weight.md)
- [A probability with bounded density integrating countably many random variables](../one-period-nondominated-arbitrage-and-superhedging/bounded-density-integrating-countably-many-variables.md)
- [Projection and measurable selection for Suslin sets over the universal σ-algebra](../../../../../MeasureTheory/measures/analytic-and-universal-measurability/projection-and-selection-for-suslin-sets-over-the-universal-sigma-algebra.md)
- Joint measurability of $(y, \omega) \mapsto \Theta_y(\omega) \wedge m$ in $\mathcal B(\mathbb R^d) \otimes \mathcal U(\Omega_t)$, listed under `## Expansion`.

## Expansion

This page becomes ready once a joint-measurability prerequisite for $(y, \omega) \mapsto \Theta_y(\omega) \wedge m$ in $\mathcal B(\mathbb R^d) \otimes \mathcal U(\Omega_t)$ is stated and linked; the proof of Lemma 4.10 in Bouchard and Nutz takes this step from their Lemma 4.12.

- Prove that $(\omega, Q) \mapsto E_Q[f(\omega, \cdot)]$ is Borel when $f$ is bounded and Borel (monotone-class step sketched in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 25).
- Prove that $(\omega, Q) \mapsto E_Q[f(\omega, \cdot)]$ is upper semianalytic when $f$ is upper semianalytic (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 25, citing D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, 1978, Proposition 7.26, p. 134, and Proposition 7.48, p. 180).
- Prove that, with $\mathcal E_t(f)' = \mathcal E_t(f) 1_{\mathbb R}(\mathcal E_t(f))$ and $\Psi(\omega) = \{y \in \mathbb R^d : \mathcal E_t(f)'(\omega) + y \cdot \Delta S_{t+1}(\omega, \cdot) \ge f(\omega, \cdot)\ \mathcal P_t(\omega)\text{-quasi surely}\}$, a universally measurable selector of $\Psi$ on $\{\Psi \ne \emptyset\}$, extended by $0$, satisfies the superhedging inequality at every $\omega$ where $\mathrm{NA}(\mathcal P_t(\omega))$ holds and $f(\omega, \cdot) > -\infty$ $\mathcal P_t(\omega)$-quasi surely (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 26).
- Prove that the set-valued map $\tilde{\mathcal P}_t(\omega) = \{\tilde P\in\mathcal P(\Omega_1) : (\exists P\in\mathcal P_t(\omega),\ \tilde P\ll P),\  E_{\tilde P}[|\Delta S_{t+1}(\omega, \cdot)|] < \infty\}$ has analytic graph (sketched in Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 27, through the graph argument of an earlier lemma there).
- Using exactly the preceding family of individually dominated laws, prove that, with $\theta_y(\omega, \cdot) = f(\omega, \cdot) - \mathcal E_t(f)'(\omega) - y \cdot \Delta S_{t+1}(\omega, \cdot)$, $y \in \Psi(\omega)$ if and only if $\Theta_y(\omega) := \sup_{\tilde P \in \tilde{\mathcal P}_t(\omega)} E_{\tilde P}[\theta_y(\omega, \cdot)] \le 0$ (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 27).
- Prove that for every $\Gamma$ obtained by the Suslin operation from $\mathcal U(\Omega_t) \otimes \mathcal B(\Omega')$, with $\Omega'$ Polish, the projection of $\Gamma$ to $\Omega_t$ lies in $\mathcal U(\Omega_t)$ and carries a $\mathcal U(\Omega_t)$-measurable map $\gamma$ with graph in $\Gamma$ (used without proof in Bouchard and Nutz, 2015, arXiv:1305.6008v3, Lemma 4.11, pp. 26–27, citing S. J. Leese, 1978, Theorem 5.5, and D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, 1978, Proposition 7.42, p. 167).
- Prove that for each fixed $y \in \mathbb R^d$ the function $\omega \mapsto \Theta_y(\omega)$ is universally measurable (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 27).
- Prove that for fixed $\omega$ and $m \ge 1$ the function $y \mapsto \Theta_y(\omega) \wedge m$ is lower semicontinuous (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 27).
- Assume joint measurability of $(y,\omega)\mapsto\Theta_y(\omega)\wedge m$ in $\mathcal B(\mathbb R^d)\otimes\mathcal U(\Omega_t)$ for each positive integer $m$. Their countable supremum is $\Theta_y(\omega)$ and is jointly measurable in the same product σ-algebra (compare Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 28).
- After exchanging the coordinates, the nonpositive sublevel set of this joint function is the graph of $\Psi$. Apply the projection and selection result above to show that its projection $\{\Psi\ne\emptyset\}$ is universally measurable and choose a universally measurable position there. Use zero elsewhere (Bouchard and Nutz, 2015, arXiv:1305.6008v3, proof of Lemma 4.10, p. 28).

## Sources

- B. Bouchard and M. Nutz, "Arbitrage and duality in nondominated discrete-time models", *The Annals of Applied Probability* 25(2):823–859, 2015, <https://doi.org/10.1214/14-AAP1011>: Section 4.3, Lemma 4.10 and its proof (PDF pp. 25–28).
- arXiv:1305.6008v3 (2015), read; published as B. Bouchard and M. Nutz, *The Annals of Applied Probability* 25(2):823–859, 2015. The step locators follow this version.
