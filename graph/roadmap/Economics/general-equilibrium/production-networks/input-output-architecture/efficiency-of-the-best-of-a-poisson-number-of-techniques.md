# Efficiency of the best of a Poisson number of techniques

Let $N$ be Poisson with mean $M > 0$, and let $X_1, X_2, \dots$ be independent of $N$ and of each other, each with distribution function $G$ on $[0, \infty)$. All these random variables are almost-everywhere measurable on the same probability space. Independence from $N$ means independence of the entire sequence from $N$. Their common probability law is $\nu$ on $[0,\infty)$, and $G(q)=\nu(\{x:x\le q\})$ for every real $q$, viewing that law as a law on $\mathbb R$. The formal sequence is indexed from zero, with index $k$ corresponding to $X_{k+1}$. Let $X^* = \max_{k\le N}X_k$, with $X^* = 0$ when $N = 0$.

**Theorem.** For every $q \ge 0$, $\Pr(X^* \le q) = e^{-M(1 - G(q))}$.

## Remarks

The source's claims beyond the statement above. "Let $G(q)$ be the probability that the efficiency delivered by a single random technique is no greater than $q$. Recalling that the efficiency delivered by the technique is $z(\varphi)q_{s(\varphi)}^{\alpha}$, this is $G(q)=\int_{z_0}^{\infty}F\big((q/z)^{1/\alpha}\big)\,dH(z)$ (11)" (E. Oberfield, Econometrica 86 (2018) 559–589, Section 3, p. 573, equation (11); display set inline).

"The law of large numbers implies that, with probability 1, $\Pr(q_j\le q)=F(q)$. Using the expression for $G(q)$ from (11) gives a fixed point problem for the CDF of efficiency $F$: $F(q)=e^{-M\int_{z_0}^{\infty}[1-F((q/z)^{1/\alpha})]\,dH(z)}$ (12)" (Oberfield, Section 3, p. 573, equation (12); footnote marker omitted; display set inline).

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 3, equations (11)–(12). Pages 572–573.
