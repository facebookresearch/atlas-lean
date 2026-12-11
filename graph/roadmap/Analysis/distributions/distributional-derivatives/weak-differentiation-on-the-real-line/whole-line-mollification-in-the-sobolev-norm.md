# Whole-line mollification in the Sobolev norm

Let $k$ be a nonnegative integer and $u\in H^k(\mathbb R;\mathbb C)$: $u$ and its weak derivatives $D^j u$ through order $k$ are square-integrable, with $D^0u=u$. Choose a smooth nonnegative kernel $\rho$ of integral one with support $[-1,1]$. For $\varepsilon>0$ set $\rho_\varepsilon(t)=\varepsilon^{-1}\rho(t/\varepsilon)$ and form the convolution

$$
u_\varepsilon(x)=\int_{\mathbb R}\rho_\varepsilon(x-y)u(y)\,dy.
$$

The function $u_\varepsilon$ is smooth. For every $0\le j\le k$, its classical derivative of order $j$ satisfies

$$
u_\varepsilon^{(j)}(x)=(\rho_\varepsilon*D^j u)(x)\quad(x\in\mathbb R),
\qquad
\lim_{\varepsilon\downarrow 0}\|u_\varepsilon^{(j)}-D^j u\|_{L^2(\mathbb R)}=0.
$$

There also exist smooth, compactly supported functions $h_n$ on $\mathbb R$ with $\|h_n^{(j)}-D^j u\|_{L^2(\mathbb R)}\to0$ for every $0\le j\le k$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): applied to real and imaginary parts for complex functions.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take $n=1$ and $p=2$, componentwise for complex functions.
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): applied to real and imaginary parts for complex tests.
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): ordinary differentiation in the single real variable, componentwise.
- [Mollifier Rescaled](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): differentiation under the integral in (10.28).

## Expansion

Attach strong convergence of the rescaled convolutions in $L^2(\mathbb R)$ (Theorem 10.16, p. 261) and convergence after multiplication by the expanding cutoffs in the proof of Theorem 10.19 (p. 263).

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, ch. 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=17), World Scientific, 2001, §10.4, (10.27)–(10.28), p. 260 (kernel and classical derivatives); Theorem 10.16, p. 261; Definition 10.17, p. 262; Theorem 10.19 and its proof, p. 263.

## Related topics

- [Local smooth approximation of Sobolev functions by mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Meyers–Serrin theorem (H = W)](../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md)
