# Kahane's Gaussian interpolation inequality

Interpolating between two independent centered Gaussian vectors $X, Y \in \mathbb{R}^n$ along $Z(t) = \sqrt{t}\, X + \sqrt{1-t}\, Y$ expresses $\mathbb{E}[f(X)] - \mathbb{E}[f(Y)]$ as an integral of covariance differences weighted by mixed second derivatives $\partial_i \partial_j f$.

Let $n \ge 1$, let $X = (X_1, \dots, X_n)$ and $Y = (Y_1, \dots, Y_n)$ be independent centered Gaussian vectors in $\mathbb{R}^n$ with covariance matrices $\Sigma^X_{ij} = \mathbb{E}[X_i X_j]$ and $\Sigma^Y_{ij} = \mathbb{E}[Y_i Y_j]$, and define the interpolating Gaussian path

$$
Z(t) := \sqrt{t}\, X + \sqrt{1 - t}\, Y, \qquad t \in [0, 1].
$$

Let $f : \mathbb{R}^n \to \mathbb{R}$ be $C^2$ with moderate growth: for every $a > 0$ and every $u \in \{f, \partial_i f, \partial_i \partial_j f\}$, $\lim_{\|x\|_2 \to \infty} |u(x)| e^{-a \|x\|_2^2} = 0$.

**Theorem (Kahane, 1986; Vershynin, Theorem 7.2.5).**

1. (Gaussian interpolation identity.) The function $t \mapsto \mathbb{E}[f(Z(t))]$ is continuous on $[0, 1]$, differentiable on $(0, 1)$, and satisfies

$$
\frac{d}{dt}\, \mathbb{E}\bigl[f(Z(t))\bigr] = \frac{1}{2} \sum_{i, j = 1}^{n} \bigl(\Sigma^X_{ij} - \Sigma^Y_{ij}\bigr)\, \mathbb{E}\bigl[\partial_i \partial_j f(Z(t))\bigr],
\qquad t \in (0, 1).
$$

2. (Kahane's sign-comparison inequality.) Suppose the index pairs are partitioned into disjoint sets $A, B \subset \{1, \dots, n\}^2$ such that:
   - $\Sigma^X_{ij} = \Sigma^Y_{ij}$ for all $(i, j) \notin A \cup B$ (in particular, on the diagonal $i = j$ when variances match);
   - $\Sigma^X_{ij} \le \Sigma^Y_{ij}$ and $\partial_i \partial_j f(x) \ge 0$ for all $(i, j) \in A$ and $x \in \mathbb{R}^n$;
   - $\Sigma^X_{ij} \ge \Sigma^Y_{ij}$ and $\partial_i \partial_j f(x) \le 0$ for all $(i, j) \in B$ and $x \in \mathbb{R}^n$.

Then $\frac{d}{dt}\mathbb{E}[f(Z(t))] \le 0$ for every $t \in (0, 1)$, and consequently

$$
\mathbb{E}\bigl[f(X)\bigr] \le \mathbb{E}\bigl[f(Y)\bigr].
$$

*Proof idea.* Differentiating under the expectation gives $\frac{d}{dt} \mathbb{E}[f(Z(t))] = \frac{1}{2}\sum_{i=1}^n \mathbb{E}\bigl[(\frac{1}{\sqrt{t}} X_i - \frac{1}{\sqrt{1-t}} Y_i)\,\partial_i f(Z(t))\bigr]$. Applying multivariate Gaussian integration by parts (Stein's lemma) to $X$ and $Y$ separately yields the exact Hessian-covariance formula.

## Depends on

None.

## Proof depends on

- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): univariate Stein's lemma (Gaussian integration by parts)
- [Stein's lemma, coordinate form](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sub-mul-pi-gaussian-real.md): coordinatewise multivariate Stein integration by parts

## Sources

- J.-P. Kahane, "Une inégalité du type de Slepian et Gordon sur les processus gaussiens", *Israel Journal of Mathematics* 55 (1986), 109–110, Theorem, [doi:10.1007/BF02772698](https://doi.org/10.1007/BF02772698).
- R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*, Cambridge University Press, 2018, Theorem 7.2.5 and Lemma 7.2.7, [doi:10.1017/9781108231596](https://doi.org/10.1017/9781108231596).
