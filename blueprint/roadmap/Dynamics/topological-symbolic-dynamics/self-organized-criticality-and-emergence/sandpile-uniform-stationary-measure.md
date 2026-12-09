# Uniform stationary measure of the driven sandpile

The driven Abelian sandpile chain on the recurrent configurations has the uniform distribution as its unique stationary distribution.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced Laplacian $\Delta_s$. In the discrete-time Markov chain on $\mathcal{R}(G, s)$ that at each step picks a vertex $u \in \tilde{V}$ with positive probability $p_u > 0$ ($\sum_{u \in \tilde{V}} p_u = 1$) and transitions $c \mapsto c \oplus e_u = \operatorname{stab}(c + e_u)$, the uniform distribution $\mu_{\mathrm{unif}}$ on $\mathcal{R}(G, s)$ (assigning mass $1 / \tau(G)$ to each recurrent configuration) is the unique stationary distribution.

## Proof idea

Because $(\mathcal{R}(G, s), \oplus)$ is a finite abelian group, each translation $c \mapsto c \oplus e_u$ is a bijection on $\mathcal{R}(G, s)$, so the transition matrix $P$ is doubly stochastic and preserves $\mu_{\mathrm{unif}}$; since the cosets of $\{e_a : a \in \tilde{V}\}$ generate the sandpile group $K(G, s)$ and $p_a > 0$ for all $a$, the chain is irreducible, making $\mu_{\mathrm{unif}}$ unique.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)

## Proof depends on

- [Sandpile group isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md)
- [Order of the sandpile group equals the number of spanning trees](sandpile-group-order-equals-spanning-trees.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616, Equations (12)–(14).
- D. Dhar, ["Theoretical studies of self-organized criticality"](https://doi.org/10.1016/j.physa.2006.04.004), *Physica A* 369 (2006), no. 1, 29–70, Section 4.1.
