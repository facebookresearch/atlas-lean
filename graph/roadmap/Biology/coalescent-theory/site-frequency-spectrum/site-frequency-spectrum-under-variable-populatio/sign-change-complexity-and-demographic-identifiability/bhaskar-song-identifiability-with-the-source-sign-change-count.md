# Bhaskar–Song identifiability theorems with the source's sign-change count

Bhaskar and Song (2014) state their identifiability theorems for population-size histories with the sign-change count of their Definition 3 and the sign-change complexity $S(F)$ of their Definition 4: for a function family $F$ with $S(F) < \infty$, two distinct models in $F$ whose first-coalescence means $c_2, \dots, c_n$ are finite give distinct means $(c_2, \dots, c_n)$ when $n \ge S(F) + 2$ (Theorem 5), and two distinct models with at most $K$ pieces from $F$ whose first-coalescence means $c_2, \dots, c_n$ are finite do so when $n \ge 2K + (2K - 1)S(F)$ (Theorem 6). The [generalized Descartes rule and sign-change complexity](generalized-descartes-rule-and-sign-change-complexity.md) states these theorems with the alternation count of the [sign-variation bound for Laplace transforms](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sign-variation-bound-for-laplace-transforms.md) in place of Definition 3, and under the further hypotheses $R_f(\infty) = \infty$ and exponential order below $1$, and the [identifiability of piecewise-exponential demographies](identifiability-of-piecewise-exponential-demographies-from-the-sfs.md) states the source's Corollaries 7–9. The target here is Theorems 5 and 6 with the source's Definitions 3 and 4.

## Depends on

- [Generalized Descartes rule and sign-change complexity of population size families](generalized-descartes-rule-and-sign-change-complexity.md)

## Proof depends on

- [Sign-variation bound for Laplace transforms](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/sign-variation-bound-for-laplace-transforms.md)
- [Expected time to the first coalescence](../first-coal-mean.md): $c_m$ as an integral over time, rewritten in $\tau=R_\eta(s)$ for the root step.
- [Least upper bound of a subset](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): the sign change complexity is a supremum.

## Expansion

- Define, for a function $g$ on an interval $(a,b)$, a sign change point of $g$ as a $t\in(a,b)$ for which there are $\varepsilon>0$ and $t'\ge t$ with $(t-\varepsilon,t)\subseteq(a,b)$, $(t',t'+\varepsilon)\subseteq(a,b)$, $g=0$ on $(t,t')$ and $g(x)g(y)<0$ for all $x\in(t-\varepsilon,t)$ and $y\in(t',t'+\varepsilon)$, and the number $\sigma(g)$ of sign changes of $g$ as the number of its sign change points (Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.3, Definition 3).
- Define the sign change complexity $\mathcal S(\mathcal F)$ of a family $\mathcal F$ of positive continuous size functions as the [supremum](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md) of $\sigma(g)$ over $f_1,f_2\in\mathcal F$ and $a\ge0$, where $g(\tau)=\widetilde f_1(\tau)-\widetilde f_2(\tau-a)$ has domain $\{\tau\ge0:\tau\in R_{f_1}(\mathbb R_{\ge0}),\ \tau-a\in R_{f_2}(\mathbb R_{\ge0})\}$, with $R_f(t)=\int_0^t f(x)^{-1}\,dx$ and $\widetilde f(\tau)=f(R_f^{-1}(\tau))$ on $R_f(\mathbb R_{\ge0})$, and, for the space $\mathcal M_K(\mathcal F)$ of size histories that are piecewise over $\mathcal F$ with at most $K$ pieces, $\mathcal S(\mathcal M_K(\mathcal F))$ as the supremum of $\sigma(\widetilde\eta_1-\widetilde\eta_2)$ over $\eta_1,\eta_2\in\mathcal M_K(\mathcal F)$ (Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.3, Definition 4).
- Prove that if two size histories $\eta_1,\eta_2$ have the same finite first-coalescence means $c_m$ for $2\le m\le n$, then $G(x)=\int_0^\infty(\widetilde\eta_1(\tau)-\widetilde\eta_2(\tau))e^{-x\tau}\,d\tau$ vanishes at $x=\binom m2$ for $2\le m\le n$ (Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 3, proof of Theorem 5).
2. For families whose pieces are analytic and extend analytically across their finite endpoints, the zero set of a difference of time-rescaled histories in each bounded interval is a finite union of points and intervals, so the count of Definition 3 equals the alternation count; this comparison is not stated in the source.
3. Theorems 5 and 6 with Definitions 3 and 4, from the sign-variation bound applied at the points $\binom m2$, $2 \le m \le n$. This route covers the families on which the count of Definition 3 agrees with the alternation count (for example, families with analytic pieces, item 2) and whose time-rescaled members have exponential order below $1$.

## Sources

- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493, Section 2 (Definitions 3 and 4, Theorems 5 and 6). <https://doi.org/10.1214/14-AOS1264> (preprint <https://arxiv.org/abs/1309.5056>)
- A. Bhaskar and Y. S. Song, arXiv:1309.5056v3 (IMS electronic reprint of Ann. Statist. 42 (2014), 2469–2493), read (SHA-256 437274f7209b6f7467b48a8803d93aca71fbbb808c674a022962e058189d1ff2).
