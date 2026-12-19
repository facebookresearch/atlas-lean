# Gauge regularizers inducing Gaussian process priors

Let $\mathcal A$ be a finite alphabet and consider the sequences $x \in \mathcal A^\ell$. Index **weight space** by the [subsequence features](../../subsequence-feature.md) $(S, s)$, with $S \subseteq [\ell]$ a set of positions and $s \in \mathcal A^{S}$ (including $S = \varnothing$), and let $\Phi$ be the [design matrix](../../design-matrix.md), with $\Phi_{x,(S,s)} = 1$ if $x[S] = s$ and $0$ otherwise, so that a weight vector $w$ represents the landscape $f = \Phi w$. The [gauge freedoms](../../gauge-freedoms.md) are $G = \{w : \Phi w = 0\}$; a [linear gauge](../../is-linear-gauge.md) is a real subspace $\Theta$ of weight space complementary to $G$.

For a number $t$ of measurements, training sequences $X = (X_1, \dots, X_t)$ (repetitions allowed), measurements $y \in \mathbb R^t$ and $\beta > 0$, write $\Phi_X$ for the rows of $\Phi$ at $X$ and $w(\Lambda, \beta) = (\Phi_X^{\mathsf T}\Phi_X + \beta\Lambda)^{-1}\Phi_X^{\mathsf T} y$ for the penalized estimate with a matrix $\Lambda$ on weight space. $\Lambda$ is a [$\Theta$-regularizer](../../is-gauge-regularizer.md) if it is positive definite and $w(\Lambda, \beta) \in \Theta$ for all $t$, $X$, $y$ and $\beta > 0$. For a kernel $K$ on sequences, $\Lambda$ [induces](../../induces-prior.md) the Gaussian process prior $\mathcal N(0, K)$ if, for all $t$, $X$, $y$ and $\sigma^2 > 0$, the landscape $\Phi\, w(\Lambda, \sigma^2)$ is the [posterior mean](../../posterior-mean.md) $K_{*X}(K_{XX} + \sigma^2 I)^{-1} y$ of [Gaussian-process regression](../../../../../ComputerScience/machine-learning/supervised-learning/gaussian-process-regression/map-targets-eq.md), where $K_{*X}$ is the matrix of the columns of $K$ at $X$ and $K_{XX}$ that of its rows and columns at $X$.

**Theorem.** Let $\Theta$ be a linear gauge, $K$ a positive-definite kernel on sequence space and $B$ a real matrix, with a column for each subsequence feature, whose nullspace is exactly $\Theta$. Then

$$\Lambda = \Phi^{\mathsf T} K^{-1} \Phi + B^{\mathsf T} B$$

is a $\Theta$-regularizer that induces the Gaussian process prior $\mathcal N(0, K)$.

## Sources

- S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou, D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing", *Journal of Mathematical Biology* (2026), Sections 2–3 (Definitions 1–6, Lemmas 1–5, Theorem 1), <https://doi.org/10.1007/s00285-026-02398-y> (PMC13128692). The statement above is Theorem 1 (Sect. 3) and its proof (Sect. 3.3); the source states the definitions for a set of training sequences, with the estimate as the minimizer of the objective and the MAP estimate.
