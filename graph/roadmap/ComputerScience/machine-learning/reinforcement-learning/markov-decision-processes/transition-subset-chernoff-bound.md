# One-sided Chernoff bound for an empirical transition subset

Let $E$ be a finite nonempty state set, let $p$ be a probability law on $E$, and let $X_1,\ldots,X_n$ be independent draws with law $p$, where $n$ is a positive integer. For a fixed $B\subseteq E$, let $b=\sum_{x\in B}p(x)$ and let $\hat b_n$ be the fraction of draws in $B$. For $u,v\in[0,1]$ define the binary divergence $D_{\mathrm B}(u\Vert v)=u\log(u/v)+(1-u)\log((1-u)/(1-v))$ using natural logarithms. A term of weight zero is zero, and a positive weight with zero denominator contributes $+\infty$. For $v\in[0,1]$ and $u\notin[0,1]$, set $D_{\mathrm B}(u\Vert v)=+\infty$, and take $\exp(-\infty)=0$. For every $\eta>0$,

$$
\Pr[\hat b_n-b\ge\eta]\le\exp\!\bigl(-nD_{\mathrm B}(b+\eta\Vert b)\bigr).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, "Inequalities for the L1 Deviation of the Empirical Distribution", HP Laboratories Technical Report HPL-2003-97 (R.1), 2003, Section 4, equation (16), p. 6.
