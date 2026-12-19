# A nonconvex margin loss with the hinge divergence generator

**Lemma (Nguyen–Wainwright–Jordan, Section 2.1.1, equation (10), p. 884).** For a real margin $\alpha$, define the nonconvex margin loss $\phi:\mathbb R\to[0,\infty)$ by

$$
\phi(\alpha)=
\begin{cases}
2-e^\alpha,&\alpha\le 0,\\
e^{-\alpha},&\alpha>0.
\end{cases}
$$

Its divergence generator is the same as the hinge loss generator: for every $u\ge 0$,

$$
-\inf_{\alpha\in\mathbb R}\bigl(u\phi(\alpha)+\phi(-\alpha)\bigr)=-2\min\{u,1\}.
$$

## Depends on

- [Hinge and zero-one loss have proportional divergence generators](hinge-and-zero-one-divergence-generators.md)

## Sources

- X. Nguyen, M. J. Wainwright and M. I. Jordan, *On surrogate loss functions and f-divergences*, Annals of Statistics 37(2) (2009), Section 2, equation (6), p. 882, and Section 2.1.1, equation (10) and the discussion immediately following it, p. 884. <https://doi.org/10.1214/08-AOS595>
