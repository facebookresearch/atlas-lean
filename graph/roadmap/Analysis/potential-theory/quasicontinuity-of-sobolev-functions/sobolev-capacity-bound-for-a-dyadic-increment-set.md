# Sobolev capacity bound for a dyadic increment set

**Lemma (Kinnunen, §4.3, proof of Theorem 4.22).** Fix a positive integer $n$ and $1<p<\infty$. Let $u,v$ be real continuous functions in $W^{1,p}(\mathbb R^n)$, and let $i$ be a positive integer. The set $E_i=\{x\in\mathbb R^n: |u(x)-v(x)|>2^{-i}\}$ is open and satisfies

$$
\operatorname{cap}_p(E_i)\le 2^{ip}\int_{\mathbb R^n}\bigl(|u-v|^p+|\nabla(u-v)|^p\bigr)\,dx.
$$

Here $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over real $w\in W^{1,p}(\mathbb R^n)$ with $w\ge 1$ Lebesgue-almost everywhere on an open neighborhood of $A$, with empty infimum $+\infty$. The gradient norms are Euclidean. The admissible test used for $E_i$ is $2^i|u-v|$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the estimate uses the full first-order Sobolev energy of the difference.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): continuity of the absolute difference makes its strict superlevel set open.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Department of Mathematics, Aalto University, 2026, §4.3, [proof of Theorem 4.22, printed p. 106](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=109), the estimate for consecutive terms of the selected subsequence; §4.1, [Definition 4.1, printed p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), for the capacity convention.
