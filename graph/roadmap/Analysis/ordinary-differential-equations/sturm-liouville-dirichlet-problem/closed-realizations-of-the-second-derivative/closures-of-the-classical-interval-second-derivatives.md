# Closures of the classical interval second derivatives

Let $D_c$ and $M_c$ be $u\mapsto u''$ on complex $L^2(0,1)$ with, respectively, the zero-value Dirichlet domain in $C^2[0,1]$ and the whole of $C^2[0,1]$. Neither operator is closed. Both are closable, and their graph closures are

$$
\overline{D_c}=D,\qquad \overline{M_c}=M,
$$

where $D$ has domain $\{u\in H^2(0,1):u(0)=u(1)=0\}$ and $M$ has domain $H^2(0,1)$, both acting by $u''$. The graph closure is the operator whose graph consists of limits of pairs $(u_j,u_j'')$ in $L^2\times L^2$. The closure of $D_c$ is self-adjoint (it equals its Hilbert adjoint), so $D_c$ is essentially self-adjoint. The closure of $M_c$ is not self-adjoint.

## Depends on

- [Domains for the interval second derivative](domains-for-the-interval-second-derivative.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Adjoint domains of the interval second derivative](adjoint-domains-of-the-interval-second-derivative.md): $D$ and $M$ are adjoints of densely defined operators, hence closed: the adjoint witness identity passes to a limit of graph pairs by continuity of each inner product. They extend the corresponding classical operators. Moreover $D^*=D$ whereas $M^*=B\ne M$ (the constant function belongs only to the larger domain).
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): smooth approximation in $H^2$ gives convergence of the function and its second derivative in $L^2$, so $M_c$ is graph-dense in $M$.
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): for $u\in D$, a smooth approximant $v_j\to u$ in $H^2$ has both endpoint values tending to zero. Subtract $(1-x)v_j(0)+xv_j(1)$; the correction tends to zero in $H^2$ and the resulting approximants lie in $D_c$. The inclusions of classical domains are proper: $x^{7/4}(1-x)$ has square-integrable weak second derivative but no continuous second derivative at zero.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=5), §10.1, Definition 10.5 and Example 10.6, printed pp. 247–248; §10.4, Theorem 10.22, pp. 264–265 (smooth approximation up to the endpoints).
- [Closedness of the adjoint of a densely defined partial operator in pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L331-L341).
