# Order and commutation of iterated weak partials

Let $\Omega\subseteq\mathbb R^n$ be open, let $k\ge1$ be an integer and $1\le p\le\infty$, and take a real $u\in W^{k,p}(\Omega)$. Write $D^\alpha$ for the weak derivative with multi-index $\alpha\in\mathbb N_0^n$ of order $|\alpha|=\sum_j\alpha_j$, with $D^0u=u$.

For $1\le |\alpha|\le k$, one has $D^\alpha u\in W^{k-|\alpha|,p}(\Omega)$, where $W^{0,p}(\Omega)=L^p(\Omega)$. For every $\beta\in\mathbb N_0^n$ with $|\alpha|+|\beta|\le k$, both iterated weak derivatives exist and

$$
D^\beta(D^\alpha u)=D^{\alpha+\beta}u=D^\alpha(D^\beta u)
\qquad\text{Lebesgue-almost everywhere in }\Omega.
$$

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Multi-indices of order at most `k`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/multi-indices.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): for every $\varphi\in C_c^\infty(\Omega)$, $D^\beta\varphi$ is again a test on $\Omega$. Its support lies in the support of $\varphi$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): interchange adjacent classical derivatives of the smooth test function, giving $D^\alpha D^\beta\varphi=D^{\alpha+\beta}\varphi$.
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): the test integral $\int_\Omega D^\alpha u\,D^\beta\varphi$ equals $(-1)^{|\alpha|}\int_\Omega u D^{\alpha+\beta}\varphi=(-1)^{|\beta|}\int_\Omega D^{\alpha+\beta}u\,\varphi$. Thus $D^{\alpha+\beta}u$ represents the required further derivative; exchanging the indices gives the other order. Each such representative is already in $L^p(\Omega)$ by the order bound.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): in the uniqueness argument of Lemma 1.4, work on a relatively compact open subdomain. Approximate the sign of the derivative difference there in $L^1$, take an almost-everywhere convergent subsequence, and compose with a smooth bounded scalar function fixing $-1,0,1$. Multiplying by smooth interior cutoffs that tend to one gives bounded tests supported in the subdomain.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): testing the difference against these functions gives zero integral of its absolute value on the subdomain. A countable exhaustion gives equality almost everywhere in $\Omega$.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§1.3, Lemma 1.14(1)–(2), statement and proof, pp. 9–10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12); [§1.1, Lemma 1.4 and Corollary 1.6, pp. 3–4](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=6); [§1.2, Definition 1.8 and exponent conventions, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
