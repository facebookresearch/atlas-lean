# Exponential decay of the Laurent coefficients over a compact base

Let $U\subseteq\mathbb R^n$ be nonempty, open and convex, with $n\ge 1$, and let $g$ be holomorphic on $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). For $m\in\mathbb Z^n$ let $a_m$ be the common value over $x\in U$ of the [fibre integrals](fibre-integrals-independent-of-the-fibre.md)

$$a_m=\frac{1}{(2\pi i)^n}\int_{T_x}g(z)\prod_{j=1}^n z_j^{-m_j-1}\,dz_1\cdots dz_n,$$

and write $|m|=|m_1|+\cdots+|m_n|$. Then for every compact $K\subseteq U$ there are $\varepsilon>0$ and $C>0$ such that

$$|a_m z^m|\le C e^{-\varepsilon|m|}\qquad\text{for all }m\in\mathbb Z^n\text{ and all }z\in\ell^{-1}(K).$$

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Cauchy integrals over log-modulus fibres do not depend on the fibre](fibre-integrals-independent-of-the-fibre.md)

## Proof depends on

- [Cauchy integrals over log-modulus fibres do not depend on the fibre](fibre-integrals-independent-of-the-fibre.md)
- [ML estimate for contour integrals](../../../../../Analysis/complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Proof outline

On a fibre $T_y$ with $y\in U$, the estimate of the iterated circle integral by the maximum of its integrand gives $|a_m|\le e^{-m\cdot y}\max_{T_y}|g|$, since $|z^m|=e^{m\cdot y}$ there. For $x\in U$ choose $\delta>0$ with $x+[-2\delta,2\delta]^n\subseteq U$; for $x'$ within $\delta$ of $x$ in each coordinate and $z\in T_{x'}$, taking $y=x'+\delta\,(\operatorname{sign}m_1,\ldots,\operatorname{sign}m_n)$ gives $|a_mz^m|\le e^{-\delta|m|}\max_{\ell^{-1}(x+[-2\delta,2\delta]^n)}|g|$. Finitely many such neighbourhoods cover $K$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1, the proof of Theorem 6.4, printed p. 156: "for $\varepsilon>0$ sufficiently small there exists a neighborhood $N(x)$ of $x$ in $\mathbb R^d$ and constant $C>0$ such that $|a_rz^r|\le C\exp(-\varepsilon|r|)$ for any $z\in T_e(x')$ with $x'\in N(x)$. If $K\subset B$ is any compact set, covering it with finitely many neighborhoods $N(x)$ shows that such a bound holds for all $z\in\mathrm{Relog}^{-1}(K)$"; and Ch. 1, Definition 1.1 (the notation $|r|=\sum_j|r_j|$), printed p. 19. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
