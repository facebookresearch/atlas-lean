# Linearized Cauchy–Riemann operator and Riemann–Roch index formula

The vertical linearization of $\bar\partial_J$ at a $J$-holomorphic curve on a closed Riemann surface is a real-linear Cauchy–Riemann Fredholm operator whose real Fredholm index is determined by genus and first Chern number.

Let $(\Sigma, j)$ be a closed connected Riemann surface of genus $g \ge 0$, let $(M, \omega)$ be a $2n$-dimensional symplectic manifold ($n \ge 1$) with smooth $\omega$-tame almost complex structure $J$, and let $u : \Sigma \to M$ be a smooth $J$-holomorphic curve representing $A = u_*[\Sigma] \in H_2(M; \mathbb Z)$. Fix a Sobolev exponent $p > 2$ (so $W^{1, p}(\Sigma) \hookrightarrow C^0(\Sigma)$ continuously in real dimension $2$).

1. Using a symmetric connection $\nabla$ on $TM$, the **vertical linearization** of $\bar\partial_J$ at $u$ is the bounded real-linear operator

    $$
    D_u : W^{1,p}(\Sigma, u^*TM) \to L^p\bigl(\Sigma, \Lambda^{0,1}T^*\Sigma \otimes_J u^*TM\bigr)
    $$

    given by

    $$
    D_u \xi = \frac{1}{2}(\nabla \xi + J(u)\,\nabla \xi \circ j) + \frac{1}{2}(\nabla_\xi J)(u) \circ du \circ j.
    $$

    It is independent of $\nabla$ when $\bar\partial_J u = 0$, and differs from a complex-linear $\bar\partial$-operator by a zeroth-order real-linear compact perturbation.

2. **Fredholm and Riemann–Roch theorem:** $D_u$ is a Fredholm operator whose real Fredholm index is

    $$
    \operatorname{ind}_{\mathbb R}(D_u) = \dim_{\mathbb R}\ker D_u - \dim_{\mathbb R}\operatorname{coker} D_u = n\,\chi(\Sigma) + 2\langle c_1(M, \omega), A \rangle,
    $$

    where $\chi(\Sigma) = 2 - 2g$.

## Depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)

## Proof depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md)

## Expansion

Expanding this node needs:

- The Sobolev sections $W^{1,p}$ and $L^p$ over $\Sigma$ used in the statement, which no page states yet.
- Fredholm operators and their index ([compact and Fredholm operators](../../../../Analysis/operator-theory/compact-and-fredholm/README.md)).

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), §3.1 and Appendix C, Theorem C.1.10 (Fredholm property and real Riemann–Roch theorem for real-linear Cauchy–Riemann operators).
