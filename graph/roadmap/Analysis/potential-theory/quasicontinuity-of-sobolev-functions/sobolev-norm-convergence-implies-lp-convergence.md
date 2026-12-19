# Sobolev norm convergence implies $L^p$ convergence

**Lemma (from Kinnunen, Definition 4.1).** Let $n\ge 1$ be an integer and $1<p<\infty$. For a real Sobolev class $w\in W^{1,p}(\mathbb{R}^n)$, use the norm

$$
\lVert w\rVert_{W^{1,p}(\mathbb{R}^n)}=\left(\int_{\mathbb{R}^n}\bigl(|w(x)|^p+|\nabla w(x)|^p\bigr)\,dx\right)^{1/p},
$$

where $\nabla w$ is the weak gradient and its length is Euclidean. If Sobolev classes $u_j$ converge to a class $u$ in this norm, then $\lVert u_j-u\rVert_{L^p(\mathbb{R}^n)}\to 0$, where the $L^p$ norm is taken with respect to Lebesgue measure.

Indeed, the nonnegative weak-gradient term gives

$$
\int_{\mathbb{R}^n}|u_j-u|^p\,dx\le \lVert u_j-u\rVert_{W^{1,p}(\mathbb{R}^n)}^p.
$$

Taking $p$th roots bounds the $L^p$ error by the Sobolev norm error, which tends to zero.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Monotonicity of the integral almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): bound the integral of the $p$th power of the approximation error by the Sobolev energy of that error.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), Department of Mathematics, Aalto University, 2026, Definition 4.1, printed p. 92, for the norm formula; see [§4.3, proof of Corollary 4.25](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110), printed p. 107, for its role in the approximation argument.
