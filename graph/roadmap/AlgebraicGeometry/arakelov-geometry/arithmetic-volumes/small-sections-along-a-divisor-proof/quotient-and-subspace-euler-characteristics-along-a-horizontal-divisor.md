# Quotient and subspace Euler characteristics along a horizontal divisor

Let $X$ be a normal, generically smooth arithmetic variety of dimension $n$, and let
$\bar{\mathcal{L}}$, $\bar{\mathcal{M}}$, $\bar{\mathcal{M}}'$ be hermitian line bundles on $X$,
written additively, with $\bar{\mathcal{L}}$ and $\bar{\mathcal{M}}$ ample of positive curvature;
$X(\mathbb{C})$ carries the probability measure induced by $\bar{\mathcal{L}}$, which defines $L^2$
norms. Let $s \in \Gamma(\mathcal{M}')$ be a nonzero section with $\lVert s \rVert_{\sup} < 1$ whose
divisor $Y = \operatorname{div}(s)$ is a horizontal prime divisor, so that $Y$ is an arithmetic
variety; sections over $Y$ get the $L^2$ norm of a probability measure on $Y(\mathbb{C})$. Put

$$\Gamma = \Gamma(X, N\mathcal{L} - j\mathcal{M} + \mathcal{M}') / s\,\Gamma(X, N\mathcal{L} -
j\mathcal{M}),$$

which embeds in $\Gamma(Y, N\mathcal{L} - j\mathcal{M} + \mathcal{M}')$ by restriction. Give
$\Gamma$ the quotient norm $\lVert \cdot \rVert_q$ of the $L^2$ norm on $X$ and the subspace norm
$\lVert \cdot \rVert_{\mathrm{sub}}$ of the $L^2$ norm on $Y$, with arithmetic Euler
characteristics $\chi_q(\Gamma)$ and $\chi_{\mathrm{sub}}(\Gamma)$. Then

$$\chi_q(\Gamma) \le \chi_{\mathrm{sub}}(\Gamma) + O\bigl(N^{n-2} \log(N + j)\bigr).$$

## Proof

Let $\phi$ be the quotient map onto $\Gamma$. By Gromov's inequality, in the form of Yuan's
Proposition 2.13, there is $c > 0$ with $\lVert t \rVert_{L^2} \ge c(N + j)^{-n} \lVert t
\rVert_{\sup}$, and the sup norm on $X$ bounds the $L^2$ norm of the restriction to $Y$, its
measure being a probability measure. Taking the infimum over $t \in \phi^{-1}(\gamma)$ gives
$\lVert \gamma \rVert_q \ge c(N + j)^{-n} \lVert \gamma \rVert_{\mathrm{sub}}$, so the unit ball
of $\lVert \cdot \rVert_q$ lies in $c^{-1}(N + j)^n$ times that of $\lVert \cdot
\rVert_{\mathrm{sub}}$ and $\chi_q(\Gamma) - \chi_{\mathrm{sub}}(\Gamma) \le (\operatorname{rank}
\Gamma) \log(c^{-1}(N + j)^n)$, which is $O(N^{n-2} \log(N + j))$.

## Remarks

Yuan proves this as the last step of the
[comparison along a prime divisor](euler-characteristic-along-a-prime-divisor-of-a-small-section.md),
in its setting.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../arithmetic-variety.md), for arithmetic
  Euler characteristics and quotient and subspace norms

## Proof depends on

- [Gromov's inequality](../../gromov-inequality.md), of which Yuan's Proposition 2.13 is a special
  case

## Sources

- X. Yuan, "Big line bundles over arithmetic varieties", Invent. Math. 173 (2008), 603–649,
  arXiv:math/0612424 (version 2), <https://arxiv.org/abs/math/0612424v2>: the setting of the proof
  of Lemma 2.15, p. 28, and Lemma 2.16 with its proof, p. 29. The arXiv version was read; it was not
  compared with the published text.
