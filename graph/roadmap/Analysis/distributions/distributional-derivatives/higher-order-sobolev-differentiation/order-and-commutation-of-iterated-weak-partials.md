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

- [Partial derivatives preserve test functions](../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/is-test-function-on-partial-deriv.md): apply this once per coordinate differentiation. For each test $\varphi$ on $\Omega$, $D^\beta\varphi$ is a test supported in the support of $\varphi$.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): adjacent derivatives commute on the smooth test. Thus $\int_\Omega D^\alpha u\,D^\beta\varphi=(-1)^{|\alpha|}\int_\Omega u D^{\alpha+\beta}\varphi=(-1)^{|\beta|}\int_\Omega D^{\alpha+\beta}u\,\varphi$. The derivative of combined order is already in $L^p(\Omega)$ and represents the iterated weak derivative. Exchanging the two indices gives the reverse order. By weak-derivative uniqueness (Lemma 1.4 and Corollary 1.6), representatives with these test integrals agree almost everywhere.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§1.3, Lemma 1.14(1)–(2), statement and proof, pp. 9–10](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=12); [§1.1, Lemma 1.4 and Corollary 1.6, pp. 3–4](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=6); [§1.2, Definition 1.8 and exponent conventions, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7).
- Pinned Mathlib proves the [open-set uniqueness criterion for locally integrable functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean#L202-L211): apply it to the difference of the two representatives, extended by zero outside the open set. The tests are compactly supported inside it. This supplies the uniqueness step, not the Sobolev conclusion.
- Related pinned Mathlib result: the [whole-space directional derivative on the Hilbert Sobolev scale](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/Sobolev.lean#L318-L324) lowers real order by one for $p=2$. It does not assert the open-set multi-index commutation identity.
