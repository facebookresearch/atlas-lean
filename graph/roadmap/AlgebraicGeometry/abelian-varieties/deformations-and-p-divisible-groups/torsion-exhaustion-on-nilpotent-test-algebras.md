# Torsion exhaustion on nilpotent test algebras

Let $p$ be prime, $A$ a commutative ring with $p^a A=0$ for some $a\ge1$, and $X$ a formal group on nilpotent nonunital commutative $A$-algebras, taking short exact sequences to short exact sequences of abelian groups. For $N^{2^j}=0$ with $j\ge1$,

$$p^{aj} X(N)=0.$$

In particular $X(N)$ is the union of the kernels of $p^m$ on $X(N)$. For a module $V$ with zero multiplication the inclusion of the kernel is already an isomorphism for every $m\ge a$, naturally in $V$ and compatibly with the scalar action. Thus when finite group schemes $G_m$ represent the $p^m$-kernels on these tests, their tangent groups $\ker(G_m(A\oplus V)\to G_m(A))$ identify with $X(V)$ for $m\ge a$.

## Depends on

- [Rigidity of homomorphisms from a formal p-divisible group](formal-p-divisible-rigidity.md), for the formal group convention.
- [p-divisible group](p-divisible-group.md), for the torsion tower in the application.
- [Finite tangent functor](../../group-schemes/p-divisible-groups/pdivisible-finite-tangent-models/tangent.md), using the split square-zero ring $A\oplus V$.

## Proof depends on

- [Rigidity of homomorphisms from a formal p-divisible group](formal-p-divisible-rigidity.md), for exactness on the test algebras.
- [Tangent inclusion](../../group-schemes/p-divisible-groups/pdivisible-finite-tangent-models/tangent-inclusion.md), for passage from finite levels to the tangent of the tower.

## Expansion

Check the convention for representing the kernel on a nonunital test: take the kernel of reduction from the split extension to the base. On zero-product modules, apply the functor to a split sum to recover addition of maps from the diagonal and the sum map. Then multiplication by $p^a$ carries $X(N^i)$ into $X(N^{2i})$. Iterate, and take $V=A$ for the Lie module.

## Sources

- T. Zink, *Lectures on p-Divisible Group*, for the marked deformation problem.
