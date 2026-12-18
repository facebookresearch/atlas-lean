# Catoni's sub-Gaussian deviation bound for finite-variance distributions

Given a known variance upper bound $v \ge \sigma^2$ and $n > 2 \log(1/\delta)$, Catoni's $M$-estimator achieves deviation $\sqrt{2 v \log(1/\delta) / (n - 2 \log(1/\delta))}$ with probability at least $1 - 2\delta$, matching the optimal Gaussian leading constant $\sqrt{2}$.

Let $n \ge 1$, let $X_1, \dots, X_n$ be i.i.d. real random variables with mean $\mu \in \mathbb{R}$ and finite variance $\sigma^2 \le v$ for a known bound $v > 0$, and let $\delta \in (0, 1/2)$ satisfy $n > 2 \log(1/\delta)$. Let $\psi$ be a continuous, nondecreasing Catoni influence function, and set the scale parameter

$$
\alpha = \sqrt{\frac{2 \log(1/\delta)}{n v} \left(1 - \frac{2 \log(1/\delta)}{n}\right)} > 0.
$$

Then with probability at least $1 - 2\delta$, every root $\hat{\mu}_\alpha$ of the empirical score $r_\alpha(\theta) = \frac{1}{\alpha n} \sum_{i=1}^n \psi(\alpha(X_i - \theta))$ satisfies

$$
|\hat{\mu}_\alpha - \mu| \le \sqrt{\frac{2 v \log(1/\delta)}{n - 2 \log(1/\delta)}}.
$$

The page assumes that $\psi$ is continuous; Catoni's Proposition 2.4 is stated for every non-decreasing $\psi$ satisfying his inequalities (2.1).

The proof bounds the exponential moment $\mathbb{E}[\exp(\alpha n r_\alpha(\theta))] \le \exp\bigl(n\alpha(\mu - \theta) + \frac{n\alpha^2}{2}(v + (\mu - \theta)^2)\bigr)$ using $\exp(\psi(x)) \le 1 + x + x^2/2$ and $1 + u \le e^u$, applies Markov's inequality at the two deterministic roots $\theta_\pm = \mu \pm \sqrt{2 v \log(1/\delta)/(n - 2\log(1/\delta))}$ of the quadratic upper and lower envelopes, and uses monotonicity of $r_\alpha$.

## Depends on

- [Catoni's influence function and M-estimator](catoni-influence-function-and-m-estimator.md)

## Proof depends on

- [Catoni's influence function and M-estimator](catoni-influence-function-and-m-estimator.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Sources

- O. Catoni, *Challenging the empirical mean and empirical variance: a deviation study*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 48(4) (2012), 1148–1185, Proposition 2.4. <https://doi.org/10.1214/11-AIHP454>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Theorem 5. <https://doi.org/10.1007/s10208-019-09427-x>
