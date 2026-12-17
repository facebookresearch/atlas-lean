# Order-sensitive scores elicit their target

Let $\mathcal P$ be a nonempty family of probability measures on a measurable space $(\mathcal Y,\mathcal A)$, let $T:\mathcal P\to\mathbb R$, and let $A\subseteq\mathbb R$ be an interval containing $T(\mathcal P)$. Suppose $S:A\times\mathcal Y\to\mathbb R$ is a score: for each $t\in A$, the section $S(t,\cdot)$ is measurable and its expectation $R_P(t)=\int_{\mathcal Y}S(t,y)\,dP(y)$ exists for every $P\in\mathcal P$, possibly as an extended real number. Assume $S$ is order sensitive for $T$, meaning that for every $P\in\mathcal P$ and $t_1,t_2\in A$, either $t_2<t_1\le T(P)$ or $T(P)\le t_1<t_2$ implies $R_P(t_1)<R_P(t_2)$. Then $T(P)$ is the unique minimizer of $R_P$ on $A$ for every $P\in\mathcal P$, so $S$ elicits $T$.

## Depends on

- [Elicitable functionals](elicitable-functionals.md)

## Proof depends on

None.

## Sources

- I. Steinwart, C. Pasin, R. C. Williamson, and S. Zhang, "Elicitation and Identification of Properties", Proceedings of the 27th Conference on Learning Theory, PMLR 35 (2014), 482–526, https://proceedings.mlr.press/v35/steinwart14.html, Section 2, equations (1)–(2), and Appendix F, proof of Corollary 9, (v) implies (iv).
