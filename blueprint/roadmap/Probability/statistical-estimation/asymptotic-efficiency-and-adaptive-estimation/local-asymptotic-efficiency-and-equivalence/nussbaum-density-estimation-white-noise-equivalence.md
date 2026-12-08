# Nussbaum asymptotic equivalence of density estimation and Gaussian white noise

For i.i.d. observations $X_1, \dots, X_n$ from an unknown density $f$ on $[0, 1]$ lying in a Hölder ball of smoothness $\beta > 1/2$ and bounded uniformly away from zero ($f \ge \varepsilon_0 > 0$), the density estimation experiment is globally asymptotically equivalent in Le Cam distance to the Gaussian white noise experiment $dY_t = \sqrt{f(t)}\,dt + \frac{1}{2\sqrt{n}}\,dW_t$.

Let $\beta > 1/2$, $L > 0$, and $\varepsilon_0 \in (0, 1)$. Define the parameter class $\mathcal{F}(\beta, L, \varepsilon_0)$ of probability densities $f : [0, 1] \to [\varepsilon_0, \infty)$ satisfying $\int_0^1 f(x)\,dx = 1$, $\|f\|_\infty \le \varepsilon_0^{-1}$, and belonging to the Hölder ball of smoothness $\beta$ and radius $L$ on $[0, 1]$ (with $k = \lceil \beta \rceil - 1$ the largest integer strictly less than $\beta$ and $|f^{(k)}(x) - f^{(k)}(y)| \le L|x - y|^{\beta - k}$).

For each $n \ge 1$, define two statistical experiments indexed by $\Theta = \mathcal{F}(\beta, L, \varepsilon_0)$:

1. $\mathcal{E}_n = \bigl([0, 1]^n, \mathcal{B}([0, 1]^n), \{P_f^{\otimes n} : f \in \mathcal{F}(\beta, L, \varepsilon_0)\}\bigr)$, where $P_f(dx) = f(x)\,dx$ (i.i.d. nonparametric density estimation).
2. $\mathcal{G}_n$: the Gaussian white noise experiment observing $(Y_t)_{t \in [0, 1]}$ solving

$$
dY_t = \sqrt{f(t)}\,dt + \frac{1}{2\sqrt{n}}\,dW_t \qquad (t \in [0, 1]),
$$

where $(W_t)_{t \in [0, 1]}$ is standard Brownian motion on $[0, 1]$.

Then $\mathcal{E}_n$ and $\mathcal{G}_n$ are globally asymptotically equivalent in Le Cam distance:

$$
\lim_{n \to \infty} \Delta(\mathcal{E}_n, \mathcal{G}_n) = 0.
$$

## Proof sketch

Nussbaum's proof proceeds in four stages: (i) replace the fixed sample size $n$ by a Poissonized sample $N \sim \mathrm{Pois}(n)$ via sample splitting and binomial/Poisson comparison; (ii) split off a vanishing sample fraction $n_1 \ll n$ to construct a preliminary uniformly consistent estimator $\hat{f}_n$ localizing $f$ inside a shrinking sup-norm ball around $f_0 = \hat{f}_n$ (where $f_0 \ge \varepsilon_0/2$ prevents singular variance blow-up); (iii) approximate the local log-likelihood of the empirical process on $m_n$ bins by a Gaussian shift experiment using the Komlós–Major–Tusnády (KMT) Hungarian coupling of empirical and Brownian bridges; and (iv) lift the localized Gaussian equivalence on every sup-norm ball to global Le Cam equivalence with $dY_t = \sqrt{f(t)}\,dt + \frac{1}{2\sqrt{n}}\,dW_t$ via variance stabilization ($\frac{d}{df}(2\sqrt{f}) = f^{-1/2}$) and the smoothness condition $\beta > 1/2$.

## Expansion

A good expansion breaks this high-level equivalence theorem into four prerequisite sub-results:

1. *Sample-splitting localization lemma:* reducing global Le Cam equivalence over $\mathcal{F}(\beta, L, \varepsilon_0)$ to uniform local equivalence on shrinking $L^\infty$-balls around a preliminary density estimator $\hat{f}_n$ using a vanishing fraction $n_1 = o(n)$ of observations.
2. *Poissonization equivalence for nonparametric point processes:* bounding the Le Cam distance between the $n$-sample i.i.d. experiment $P_f^{\otimes n}$ and the inhomogeneous Poisson point process of intensity $n f(x)\,dx$.
3. *Komlós–Major–Tusnády (KMT) Hungarian coupling for binned multinomial / empirical bridge likelihoods:* explicit coupling of the localized empirical process on $m_n$ dyadic bins to a Gaussian vector with $o(1)$ Hellinger discrepancy for $\beta > 1/2$ and $f \ge \varepsilon_0 > 0$.
4. *Square-root variance stabilization to white noise:* showing global Le Cam convergence of the localized Gaussian bin experiment to $dY_t = \sqrt{f(t)}\,dt + \frac{1}{2\sqrt{n}}\,dW_t$.

## Depends on

- [Le Cam pseudometric and experiment types](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/le-cam-pseudometric.md)
- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)

## Proof depends on

- [Brown–Low asymptotic equivalence of nonparametric regression and Gaussian white noise](brown-low-nonparametric-regression-equivalence.md)
- [Subadditivity and tensorization of Le Cam deficiency for product experiments](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/product-experiment-deficiency-subadditivity.md)
- [Comparison of scaled Poisson experiments](../../minimax-lower-bounds/comparison-of-statistical-experiments/le-cam-deficiency-and-torgersen-comparison/poisson-experiment-comparison.md)
- [Hellinger distance](../../../convergence-of-measures/hellinger-distance/hellinger-dist.md)

## Sources

- M. Nussbaum, "Asymptotic equivalence of density estimation and Gaussian white noise", *Annals of Statistics* 24(6) (1996), 2399–2430, Theorem 2.1, [DOI:10.1214/aos/1032181160](https://doi.org/10.1214/aos/1032181160).
- L. D. Brown, A. V. Carter, M. G. Low, and C.-H. Zhang, "Equivalence theory for density estimation, Poisson processes and Gaussian white noise with drift", *Annals of Statistics* 32(5) (2004), 2074–2097, [DOI:10.1214/009053604000000012](https://doi.org/10.1214/009053604000000012).
