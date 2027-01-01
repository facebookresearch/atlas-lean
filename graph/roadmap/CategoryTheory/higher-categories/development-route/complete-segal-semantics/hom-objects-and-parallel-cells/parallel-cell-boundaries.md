# Parallel cells with a fixed boundary

Let $C$ be a fibrant complete $N$-fold Segal space, $N\ge 0$. Write $V(D)$ for the vertices at the all-zero index of a diagram $D$, or the vertices of the space itself at height zero. Use the following notation for successive applications of the endpoint hom construction.

Start with $D_0=C$ and the empty boundary. To specify a boundary of depth $k$, for $0\le k\le N$, retain the ordered pairs $(a_i,b_i)$ for $0\le i < k$, chosen in turn by

$$
a_i,b_i\in V(D_i),\qquad D_{i+1}=H_{D_i}(a_i,b_i).
$$

A $k$-cell with this boundary is a vertex of $D_k$, of remaining height $N-k$. Two such cells are parallel when they are taken over the same boundary, including all earlier pairs. For $k>0$ their immediate source and target are $a_{k-1}$ and $b_{k-1}$. The homotopy fibres keep the endpoint identifications; the definition does not impose strict equality on the lower faces of arbitrary simplices of $C$.

At height zero there are just the vertices of the given space in this indexing. At height one the arrows with endpoints $x,y$ are points of the mapping space. At height two, for $f,g$ in $V(H_C(x,y))$, the two-cells are points of $H_{H_C(x,y)}(f,g)$. At height three this last hom is itself one-fold: a three-cell has as endpoints two objects of it, with the same $f,g$ and $x,y$.

For the special boundary that starts with $(x,x)$ and then takes the identity of the preceding stage twice at each step, the notation is $D_k=\Omega_x^k C$, with $\Omega_x^0 C=C$.

## Depends on

- [The hom object as an endpoint fibre](endpoint-hom-fibre.md)
- [Completeness of lower-height hom objects](hom-completeness.md)
- [Kan complex](../../../../../Topology/simplicial-homotopy-theory/kan-complex.md)

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=21), *Algebraic & Geometric Topology* 19 (2019), §2.2.1 (pp. 553–554) for globular boundaries through dimension three, Definition 2.17 and Definitions 2.20–2.21 (pp. 560–561) for the hom and the iterated identity case.
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/pdf/1502.06526v3#page=14), *Advances in Mathematics* 307 (2017), arXiv:1502.06526v3, §3, opening paragraph and Definition 3.3 (pp. 14–15) for the two faces of a globe glued along their common boundary.
- Rune Haugseng, [*Iterated spans and classical topological field theories*](https://arxiv.org/pdf/1409.0837v5#page=19), *Mathematische Zeitschrift* 289 (2018), arXiv:1409.0837v5, Definitions 4.9–4.10 (p. 19) and Theorem 7.18 (p. 36) for the cell spaces and the lower-height hom at each step.
