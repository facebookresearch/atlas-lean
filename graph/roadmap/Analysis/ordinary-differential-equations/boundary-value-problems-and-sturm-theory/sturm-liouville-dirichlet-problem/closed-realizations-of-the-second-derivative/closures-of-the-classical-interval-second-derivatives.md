# Closures of the classical interval second derivatives

Let $D_c$ and $M_c$ be $u\mapsto u''$ on complex $L^2(0,1)$ with, respectively, the zero-value Dirichlet domain in $C^2[0,1]$ and the whole of $C^2[0,1]$. Neither operator is closed. Both are closable, and their graph closures are

$$
\overline{D_c}=D,\qquad \overline{M_c}=M,
$$

where $D$ has domain $\{u\in H^2(0,1):u(0)=u(1)=0\}$ and $M$ has domain $H^2(0,1)$, both acting by $u''$. The graph closure is the operator whose graph consists of limits of pairs $(u_j,u_j'')$ in $L^2\times L^2$. The closure of $D_c$ is self-adjoint (it equals its Hilbert adjoint), so $D_c$ is essentially self-adjoint. The closure of $M_c$ is not self-adjoint.

The operator $D_c$ is symmetric: $\langle\varphi,D_c\psi\rangle=\langle D_c\varphi,\psi\rangle$ for all $\varphi,\psi\in D(D_c)$; equivalently $D_c\subseteq D_c^*=D$.

## Depends on

- [Symmetric operator](../../../../operator-theory/symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [Essentially self-adjoint operator and core](../../../../operator-theory/symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md)
- [Closable operator and its closure](../../../../operator-theory/symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)
- [Domains for the interval second derivative](domains-for-the-interval-second-derivative.md)
- [Closedness of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): closedness uses the graph in the product topology, not a closed operator domain in $L^2$.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The adjoint of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md): equality to the adjoint includes equality of domains; this is tested on the graph closure for essential self-adjointness.

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../../../operator-theory/symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md)
- [Adjoint domains of the interval second derivative](adjoint-domains-of-the-interval-second-derivative.md): $D$ and $M$ are adjoints of densely defined operators, hence closed: the adjoint witness identity passes to a limit of graph pairs by continuity of each inner product. They extend the corresponding classical operators. Moreover $D^*=D$ whereas $M^*=B\ne M$ (the constant function belongs only to the larger domain).
- [Global approximation by functions smooth up to the boundary on C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/global-smooth-approximation-up-to-boundary.md): smooth approximation in $H^2$ gives convergence of the function and its second derivative in $L^2$, so $M_c$ is graph-dense in $M$.
- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): for $u\in D$, a smooth approximant $v_j\to u$ in $H^2$ has both endpoint values tending to zero. Subtract $(1-x)v_j(0)+xv_j(1)$; the correction tends to zero in $H^2$ and the resulting approximants lie in $D_c$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=5), §10.1, Definition 10.5 and Example 10.6, printed pp. 247–248; §10.4, Theorem 10.22, pp. 264–265 (smooth approximation up to the endpoints).
- Closedness of the adjoint of a densely defined Hilbert-space operator is posed as an exercise in Hunter–Nachtergaele, §10.8, Exercise 10.7, p. 282. Pinned Mathlib proves [closedness of the partial adjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/LinearPMap.lean#L331 "LinearPMap.adjoint_isClosed").
