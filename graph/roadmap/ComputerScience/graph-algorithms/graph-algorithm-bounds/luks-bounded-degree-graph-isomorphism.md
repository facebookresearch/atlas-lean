# Luks's theorem: polynomial-time Graph Isomorphism for bounded-degree graphs

Isomorphism of graphs of bounded maximum degree is decidable in polynomial time via permutation-group divide-and-conquer, introducing the group-theoretic machinery underlying Babai's quasipolynomial-time Graph Isomorphism algorithm.

**Theorem (Luks, 1982).** For every fixed integer $d \ge 1$, there exists a deterministic algorithm that decides whether two $n$-vertex graphs $G_1, G_2$ of maximum degree at most $d$ are isomorphic (and computes a generating set for $\mathrm{Aut}(G_1)$ and the coset $\mathrm{Iso}(G_1, G_2)$) in polynomial time

$$
n^{O(d)}.
$$

More generally, for every fixed class $\Gamma_d$ of finite groups whose composition factors all have order at most $d$ (or lie in $S_d$), the String Isomorphism problem for $\Gamma_d$-groups is solvable in polynomial time.

## Depends on

- [Directed graph isomorphism as a decision problem](../../../TheoryOfComputation/randomized-and-quantum-complexity/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-dec.md)

## Proof depends on

- [Directed graph isomorphism as a decision problem](../../../TheoryOfComputation/randomized-and-quantum-complexity/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-dec.md)

## Expansion

Formalize the Sims–Furst–Hopcroft–Luks polynomial-time permutation-group toolkit (strong generating sets, membership testing, pointwise stabilizers, and normal closure in $\mathrm{Sym}(\Omega)$) and the String Isomorphism problem for permutation groups $G \le \mathrm{Sym}(\Omega)$. Prove: (1) testing isomorphism of connected graphs of maximum degree $d$ reduces in polynomial time to computing the automorphism group of a rooted connected graph edge-by-edge via BFS layers $X_k$, whose successive quotient groups $\mathrm{Aut}(X_{k+1}) / \ker(\pi_k)$ embed in direct products of $S_d$ (so $\mathrm{Aut}(X_k) \in \Gamma_d$); and (2) Luks's recursive reduction for String Isomorphism on $G \in \Gamma_d$: decompose into orbits (chain rule) and, for transitive $G$, pass to a minimal block system of size $\le d!$ on which $G$ acts primitively, recursing on at most $d!$ cosets of the kernel of the block action.

## Sources

- E. M. Luks, "Isomorphism of graphs of bounded valence can be tested in polynomial time", *Journal of Computer and System Sciences* 25(1) (1982), 42–65 (conference version: *FOCS 1980*, 42–49).
