# Connected Cayley graphs of finite abelian groups are Hamiltonian

Every connected undirected Cayley graph on a finite abelian group of order at least $3$ contains a Hamiltonian cycle.

Let $G$ be a finite abelian group of order $|G| \ge 3$, and let $S \subseteq G \setminus \{1\}$ be a symmetric generating set ($S = S^{-1}$, $\langle S \rangle = G$). Then the undirected simple Cayley graph $\mathrm{Cay}(G, S)$ contains a Hamiltonian cycle.

The lower bound $|G| \ge 3$ is sharp: for $|G| = 2$ the unique connected Cayley graph is $K_2$, which has a Hamiltonian path but no simple cycle. A standard induction on the number of generators decomposes $\mathrm{Cay}(G, S)$ into coset copies of a subgroup Cayley graph linked cyclically by an additional generator, splicing their Hamiltonian cycles together.

## Depends on

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Graph with a Hamiltonian cycle](../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)

## Proof depends on

- [Regular Cayley graph](../../../Probability/random-walks/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Graph with a Hamiltonian cycle](../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)
- [Connected components and connectedness criterion for finite Cayley graphs](cayley-graph-connectedness-criterion.md)

## Sources

- C. C. Chen and N. F. Quimpo, *On strongly hamiltonian abelian group graphs*, in: *Combinatorial Mathematics VIII*, Lecture Notes in Mathematics 884, Springer (1981), 23–34, [DOI: 10.1007/bfb0091805](https://doi.org/10.1007/bfb0091805).
- D. Witte and J. A. Gallian, *A survey: Hamiltonian cycles in Cayley graphs*, Discrete Math. 51(3) (1984), 293–304, Theorem 2.1, [DOI: 10.1016/0012-365x(84)90010-4](https://doi.org/10.1016/0012-365x(84)90010-4).
