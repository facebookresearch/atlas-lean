# The freeness problem for semigroups

The freeness problem over a semigroup is the decision problem whose instances are finite sets of its elements and whose question is whether the set is a code: distinct finite sequences of elements of the set must have distinct products.

Let $S$ be a semigroup whose elements have a computable representation. A subset $X\subseteq S$ is a *code* if for all $m,n\ge1$ and $x_1,\dots,x_m,y_1,\dots,y_n\in X$, the equality $x_1x_2\cdots x_m=y_1y_2\cdots y_n$ is possible only when $m=n$ and $x_i=y_i$ for every $i$.

The *freeness problem over $S$*, $\mathrm{Free}[S]$, asks, given a finite subset $X\subseteq S$, whether $X$ is a code; for every natural number $k$, $\mathrm{Free}(k)[S]$ is its restriction to $k$-element subsets. Freeness of $X^+$ is a different question: $X^+$ is free iff some code $Y\subseteq X$ satisfies $X\subseteq Y^+$.

## Depends on

None.

## Proof depends on

None.

## Remarks

**The source's claims beyond the statement above.** Cassaigne and Nicolas, Section 1.1, after Definition 1.1: "Or, in other words, a subset $X$ of a semigroup $S$ is a code iff no element of $S$ has more than one factorization over $X$." Definition 1.7: "For every integer $k \ge 1$, define Free$(k)$ … as the following problem: given a $k$-element subset $X \subseteq S$, decide whether $X$ is a code." (symbol elided: $[S]$)

Example 1.9: "The decidability of Free$\big[\Sigma^{\star}\big]$ for any finite alphabet $\Sigma$ was proven by Sardinas and Patterson in 1953."

Example 1.10: "The $2$-element set $\left\{\mathbf{x},\mathbf{y}\right\}$ is not a code iff $x_{i}y_{i}=y_{i}x_{i}$ for every $i\in\llbracket 1,d\rrbracket$. Hence, if $\Sigma_{i}$ is finite for every $i\in\llbracket 1,d\rrbracket$ then Free$(2)\big[\Sigma_{1}^{\star}\times\Sigma_{2}^{\star}\times\dotsb\times\Sigma_{d}^{\star}\big]$ is decidable."

Example 1.11: "For each integer $d\geq 1$, Free$(1)\big[\mathbb{Q}^{d\times d}\big]$ is decidable in polynomial time [35] (see also Sect. 2). However, Klarner, Birget, and Satterfield proved in 1991 that Free$\big[\mathbb{N}^{3\times 3}\big]$ is undecidable."

## Related topics

- [Is Code](is-code.md)
- [Freeness Problem](freeness-problem.md)

## Sources

- Julien Cassaigne and Francois Nicolas, "On the decidability of semigroup freeness", *RAIRO - Theoretical Informatics and Applications* 46(3), 2012, pp. 355–399, doi:[10.1051/ita/2012010](https://doi.org/10.1051/ita/2012010); read in arXiv:0808.3112v4 ([arXiv](https://arxiv.org/abs/0808.3112v4)), whose numbering is used: Section 1.1 (Definitions 1.1–1.2 and Example 1.4 on codes), Definition 1.7 (the freeness problems), Remark 1.8 and Examples 1.9–1.11.
