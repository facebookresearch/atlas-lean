# Descent datum for quasi-coherent sheaves

A descent datum for quasi-coherent sheaves relative to a family of scheme morphisms $\{f_i \colon S_i \to S\}_{i \in I}$ consists of quasi-coherent $\mathcal{O}_{S_i}$-modules $\mathcal{F}_i$ and overlap isomorphisms $\varphi_{ij}$ on $S_i \times_S S_j$ satisfying the cocycle condition on triple fiber products.

Let $S$ be a scheme and let $\mathcal{U} = \{f_i \colon S_i \to S\}_{i \in I}$ be a family of morphisms of schemes with target $S$. For indices $i, j, k \in I$, write $p_0, p_1$ for the two projections from $S_i \times_S S_j$ to $S_i$ and $S_j$, and write $q_0, q_1, q_2$ and $p_{01}, p_{12}, p_{02}$ for the single and pairwise projections from $S_i \times_S S_j \times_S S_k$.

**Definition.** A **descent datum for quasi-coherent sheaves** relative to $\mathcal{U}$ is a pair $(\mathcal{F}_i, \varphi_{ij})$ consisting of a quasi-coherent $\mathcal{O}_{S_i}$-module $\mathcal{F}_i$ for each $i \in I$ and an isomorphism $\varphi_{ij} \colon p_0^* \mathcal{F}_i \to p_1^* \mathcal{F}_j$ of $\mathcal{O}_{S_i \times_S S_j}$-modules for each $(i, j) \in I \times I$ satisfying, on every triple fiber product $S_i \times_S S_j \times_S S_k$, the **cocycle condition**

$$p_{02}^* \varphi_{ik} = p_{12}^* \varphi_{jk} \circ p_{01}^* \varphi_{ij} \colon q_0^* \mathcal{F}_i \longrightarrow q_2^* \mathcal{F}_k.$$

A morphism $(\mathcal{F}_i, \varphi_{ij}) \to (\mathcal{G}_i, \psi_{ij})$ of descent data is a family of $\mathcal{O}_{S_i}$-module morphisms $\alpha_i \colon \mathcal{F}_i \to \mathcal{G}_i$ satisfying

$$\psi_{ij} \circ p_0^* \alpha_i = p_1^* \alpha_j \circ \varphi_{ij}$$

for all $i, j \in I$. A descent datum is **effective** if it is isomorphic to the canonical descent datum $(f_i^* \mathcal{F}, \mathrm{can}_{ij})$ associated to some quasi-coherent $\mathcal{O}_S$-module $\mathcal{F}$.

## Depends on

- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Cocycle condition for descent data](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/descent-coface-maps/cocycle.md)

## Proof depends on

- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Cocycle condition for descent data](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/descent-coface-maps/cocycle.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Definition ([Tag 023B](https://stacks.math.columbia.edu/tag/023B)) and Definition ([Tag 023D](https://stacks.math.columbia.edu/tag/023D)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, §4.2.1, pp. 83–85.
