# The hom category at height two

Let $C$ be a fibrant complete two-fold Segal space and let $x,y$ be vertices of $C_{0,0}$. Form the one-fold Segal space $W=H_C(x,y)$. The ordinary hom category from $x$ to $y$ is $h_1W$, defined as follows.

- Its objects are the vertices of $W_0$, that is, individual one-morphisms from $x$ to $y$ with their specified endpoints. Do not take components here.
- For objects $f,g$, its arrows from $f$ to $g$ form the set $\pi_0 H_W(f,g)$ of path components of the mapping space with that boundary.
- The identity at $f$ is the class of $s_0f$. Vertical composition uses the Segal comparison of $W$ for two successive edges, inverted on components, followed by the middle face.

For vertices $x,y,z$ of $C_{0,0}$, horizontal composition is a functor

$$
h_1 H_C(x,y)\times h_1 H_C(y,z)\longrightarrow h_1 H_C(x,z).
$$

In the first Segal direction of $C$, map the product of the two hom objects to the diagram of composable pairs with outer endpoints $x,z$, using the shared middle object $y$. Apply $h_1$ to this map and the Segal span with those outer endpoints fixed. Choose a quasi-inverse for the backwards equivalence of categories and follow it by the long-edge functor. This specifies composition on both objects and arrows of the hom categories, not bicategory coherence data.

## Depends on

- [Parallel cells with a fixed boundary](parallel-cell-boundaries.md)
- [Identities and composition in a Segal direction](segal-cell-composition.md)
- [Category](../../../../categories-and-functors/category.md)
- [Functor](../../../../categories-and-functors/functor.md)
- [Equivalence of categories](../../../../categories-and-functors/isomorphisms-equivalences-and-transport/equivalence-of-categories.md)

## References

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3#page=13), *Advances in Mathematics* 307 (2017), arXiv:1502.06526v3, Definition 2.2 (p. 10) and Definition 2.12 (p. 13) for $h_1$ and the hom categories.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=22), *Algebraic & Geometric Topology* 19 (2019), Definition 2.6 (pp. 554–555) for the horizontal composition span and choice of inverse.
