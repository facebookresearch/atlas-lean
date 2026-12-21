# Order and commutation of iterated weak partials

Let $\Omega\subseteq\mathbb R^n$ be open, let $k\ge1$ be an integer and $1\le p\le\infty$, and take a real $u\in W^{k,p}(\Omega)$. Write $D^\alpha$ for the weak derivative with multi-index $\alpha\in\mathbb N_0^n$ of order $|\alpha|=\sum_j\alpha_j$, with $D^0u=u$.

For $1\le |\alpha|\le k$, one has $D^\alpha u\in W^{k-|\alpha|,p}(\Omega)$, where $W^{0,p}(\Omega)=L^p(\Omega)$. For every $\beta\in\mathbb N_0^n$ with $|\alpha|+|\beta|\le k$, both iterated weak derivatives exist and

$$
D^\beta(D^\alpha u)=D^{\alpha+\beta}u=D^\alpha(D^\beta u)
\qquad\text{Lebesgue-almost everywhere in }\Omega.
$$

## Remarks

The source's claims beyond the statement above. In the same lemma the source also states that $W^{k,p}(\Omega)$ is closed under real linear combinations, with $D^\alpha$ linear on it; that $u\in W^{k,p}(\Omega')$ for every open $\Omega'\subset\Omega$; and Leibniz's formula $D^\alpha(\eta u)=\sum_{\beta\le\alpha}\binom{\alpha}{\beta}D^\beta\eta\,D^{\alpha-\beta}u$ for $\eta\in C_0^\infty(\Omega)$, with $\eta u\in W^{k,p}(\Omega)$ (Kinnunen, 2026, Lemma 1.14(3)–(5), p. 9).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§1.3, Lemma 1.14(1)–(2), statement and proof, pp. 9–10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12); [§1.2, Definition 1.8 and exponent conventions, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
