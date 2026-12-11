# Arbitrarily fine Markov partitions for hyperbolic toral automorphisms

Let $M\in\mathrm{GL}_N(\mathbb Z)$ have no eigenvalue of modulus one, and let $f$ be the map induced by $M$ on $\mathbb T^N=\mathbb R^N/\mathbb Z^N$. Use the quotient distance from a norm adapted to the stable and unstable splitting of $M$. For every $\varepsilon>0$, there is a finite cover of $\mathbb T^N$ by proper rectangles $R_i$ of diameter at most $\varepsilon$ satisfying the following Markov partition conditions:

- Distinct rectangles have disjoint interiors.
- Whenever $x\in\operatorname{int} R_i$ and $f(x)\in\operatorname{int} R_j$, the stable and unstable slices satisfy

    $$f(W^s_{R_i}(x))\subseteq W^s_{R_j}(f(x)),\qquad W^u_{R_j}(f(x))\subseteq f(W^u_{R_i}(x)).$$

Here a rectangle lies within the [local product scale](decoding-orbits-from-small-markov-rectangles.md) of $f$. In local stable and unstable coordinates it has the form $S\times U$. For $x=(s,u)$ its stable slice is $W^s_R(x)=S\times\{u\}$ and its unstable slice is $W^u_R(x)=\{s\}\times U$. Properness means $R=\overline{\operatorname{int} R}$.

The construction starts with a finite cover by small balls. Allowed transitions between ball centres give bi-infinite pseudo-orbits. Shadowing assigns a point of the torus to each such sequence; the images of sequences with the same time-zero symbol form a rectangle. This first cover can have overlapping interiors. Where two interiors meet, the refinement cuts one rectangle according to whether each of its two coordinates belongs to the corresponding factor of the other rectangle. These two tests give at most four pieces per pair. The distinct closures of the open cells in the common refinement are the rectangles of the Markov partition.

Source: Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=138), ENS course notes (2000–03), §12.4, Theorem 12.5 and its two-step proof, pp. 138–140; §12.1, pp. 130–132 (adapted metric, local product and shadowing, Lemmas 12.1–12.2); §12.2, pp. 132–133 (proper rectangles and the Markov conditions).

## Depends on

- [Torus](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [Hyperbolic linear map](../../smooth-dynamics/stable-manifold-theorem/is-hyperbolic-linear.md)

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Subshifts of finite type on a finitely generated group](../decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)
