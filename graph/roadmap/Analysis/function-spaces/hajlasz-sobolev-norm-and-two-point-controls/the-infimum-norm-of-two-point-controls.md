# The infimum norm of two-point controls

Let $1<p<\infty$ and let $u\in L^p(\mathbb R^n)$ be real valued, with Lebesgue measure understood. Write $\mathcal D(u)$ for the measurable functions $g:\mathbb R^n\to[0,\infty]$ for which there is a null set $N$ such that

$$
|u(x)-u(y)|\le |x-y|\,[g(x)+g(y)]
\qquad(x,y\in\mathbb R^n\setminus N,\ x\ne y).
$$

Here $|x-y|$ is Euclidean distance. For $u\in L^p(\mathbb R^n)$ put

$$
\|u\|_{M^{1,p}}=\|u\|_{L^p}+\inf_{g\in\mathcal D(u)\cap L^p}\|g\|_{L^p}\in[0,\infty],
$$

which is $+\infty$ when $\mathcal D(u)\cap L^p(\mathbb R^n)$ is empty.

## Remarks

The source's claims beyond the statement above. The source defines the Hajłasz–Sobolev space $M^{1,p}(\mathbb R^n)$ as the $u\in L^p(\mathbb R^n)$ for which some $g\in L^p(\mathbb R^n)$ lies in $\mathcal D(u)$, and gives the norm on that space; the value $+\infty$ off $M^{1,p}(\mathbb R^n)$ is this formalization's (Kinnunen, 2026, Section 5.4, Definition 5.39, p. 145).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.4, Definition 5.39 and (5.40), p. 145](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=148).
