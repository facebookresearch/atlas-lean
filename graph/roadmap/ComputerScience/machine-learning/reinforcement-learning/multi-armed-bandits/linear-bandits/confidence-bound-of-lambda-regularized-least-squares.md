# Confidence bound of Λ-regularized least squares

Let $N \ge 1$, let $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with $\lambda_i > 0$, let $R \ge 0$ and
$C \ge 0$, and let $\alpha^* \in \mathbb{R}^N$ satisfy $\lVert \alpha^* \rVert_\Lambda \le C$, where
$\lVert u \rVert_M = (u^{\mathsf T} M u)^{1/2}$. On a probability space with a filtration
$(\mathcal{F}_t)_{t \ge 0}$, let $x_1, x_2, \dots$ be random vectors in $\mathbb{R}^N$ and $r_1, r_2, \dots$ random
rewards with $x_t$ measurable for $\mathcal{F}_{t-1}$ and $r_t$ for $\mathcal{F}_t$, such that the noise
$\varepsilon_t = r_t - \langle x_t, \alpha^* \rangle$ is conditionally $R$-sub-Gaussian: for every $s \in \mathbb{R}$,

$$
\mathbb{E}\big[e^{s \varepsilon_t} \mid \mathcal{F}_{t-1}\big] \le e^{s^2 R^2 / 2}.
$$

For $t \ge 1$ let $V_t = \Lambda + \sum_{s=1}^{t-1} x_s x_s^{\mathsf T}$ and
$\hat\alpha_t = V_t^{-1} \sum_{s=1}^{t-1} r_s x_s$, the minimizer of
$\sum_{s=1}^{t-1} (\langle x_s, \alpha \rangle - r_s)^2 + \lVert \alpha \rVert_\Lambda^2$. Then for every
$\delta \in (0, 1)$, with probability at least $1 - \delta$, for every $t \ge 1$ and every $x \in \mathbb{R}^N$,

$$
\big| x^{\mathsf T} (\hat\alpha_t - \alpha^*) \big| \le \lVert x \rVert_{V_t^{-1}}
\left( R \sqrt{2 \log \frac{(\det V_t)^{1/2}}{\delta\, (\det \Lambda)^{1/2}}} + C \right).
$$

## Depends on

- [Gram matrix of the actions](elliptical-gram.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Power series of the exponential function](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-exponential-power-series.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)

## Proof depends on

- [Self-normalized bound for vector-valued martingales](../../sample-complexity-and-exploration/structured-function-approximation/self-normalized-bound-for-vector-martingales.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [The information matrix is positive definite](../../../../../Analysis/control-theory/recursive-least-squares/pos-def-rls-information.md)

With $\xi_t = \sum_{s=1}^{t-1} \varepsilon_s x_s$, the source writes
$\hat\alpha_t - \alpha^* = V_t^{-1} \xi_t - V_t^{-1} \Lambda \alpha^*$ and bounds the two terms by the
Cauchy–Schwarz inequality for the inner product of $V_t^{-1}$, by $\lVert x \rVert_{V_t^{-1}} \lVert \xi_t \rVert_{V_t^{-1}}$
and $\lVert x \rVert_{V_t^{-1}} \lVert \Lambda \alpha^* \rVert_{V_t^{-1}}$. Since $V_t - \Lambda$ is positive
semidefinite, $\lVert \Lambda \alpha^* \rVert_{V_t^{-1}} \le \lVert \alpha^* \rVert_\Lambda \le C$, and its Lemma 1,
the self-normalized bound with $V = \Lambda$, bounds $\lVert \xi_t \rVert_{V_t^{-1}}$ for all $t$ at once (p. 6 and
p. 11).

## Sources

- M. Valko, R. Munos, B. Kveton and T. Kocák, "Spectral bandits for smooth graph functions", in *Proceedings of the 31st International Conference on Machine Learning (ICML 2014)*, PMLR 32, 2014; the version read is hal-00986818v3, with the supplementary material, whose PDF pages are used here, <https://inria.hal.science/hal-00986818v3>: Section 2, the rewards and the noise (p. 3), Section 4, the estimate $\hat\alpha_t$ (p. 5), Lemmas 1 and 3 (p. 6), and the proof of Lemma 3 (p. 11).
  - **The order of the quantifiers.** Lemma 3 states the bound for a fixed $x$ and a fixed $t$, with probability at least $1 - \delta$. Its proof gives it on the event of Lemma 1, which holds for all $t$ at once, and for every $x$ on that event. The proof of Theorem 1 uses that form, at the data-dependent $x_t$ for every $t$ (p. 7), and the page states it.
  - **The noise.** The source takes $\varepsilon_t$ to be $R$-sub-Gaussian (p. 3). Its Lemma 1 is Theorem 1 of Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, "Improved Algorithms for Linear Stochastic Bandits", NIPS 2011, which needs the conditional form above with $x_t$ measurable for $\mathcal{F}_{t-1}$; the page assumes it, as the proof does.
  - **The Gram matrix.** The source writes $V_t = X_{t-1} X_{t-1}^{\mathsf T} + \Lambda$, where $X_{t-1}$ stacks the earlier vectors as rows (p. 6); the matrix it uses is the sum $\Lambda + \sum_{s < t} x_s x_s^{\mathsf T}$, as here, and as its Lemmas 4 and 5 write it (p. 6).
