# Sandpile group isomorphism with the cokernel of the reduced Laplacian

On a finite connected simple graph $G$ with sink $s$ and $\tilde{V} = V \setminus \{s\}$, sending a recurrent configuration to its coset is a group isomorphism from the sandpile group $K(G, s)$ onto $\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$; in particular every coset contains exactly one recurrent configuration.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced integer Laplacian $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$. Sending $c \in \mathcal{R}(G, s)$ to its coset $c + \Delta_s \mathbb{Z}^{\tilde{V}}$ is a group isomorphism from $K(G, s)$ onto $\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$. Equivalently, every coset of $\Delta_s \mathbb{Z}^{\tilde{V}}$ in $\mathbb{Z}^{\tilde{V}}$ contains exactly one recurrent configuration, and stabilized addition corresponds to addition of cosets.

## Proof idea

Because $\Delta_s^{-1} \ge 0$, the nonnegative integer vector $q = \operatorname{adj}(\Delta_s)\mathbf{1}$ satisfies $\Delta_s q = \det(\Delta_s)\mathbf{1} > 0$. For any $x \in \mathbb{Z}^{\tilde{V}}$, choosing $m \in \mathbb{Z}_{\ge 1}$ large makes $y = x + m \Delta_s q \ge c_{\max}$, so $\operatorname{stab}(y)$ lies in $\mathcal{R}(G, s)$ and in the coset $x + \Delta_s \mathbb{Z}^{\tilde{V}}$. For uniqueness, if $c_1, c_2 \in \mathcal{R}(G, s)$ satisfy $c_1 - c_2 = \Delta_s z$, write $z = z^+ - z^-$ and add $m \Delta_s q$ to both sides of $c_1 + \Delta_s z^- = c_2 + \Delta_s z^+$, so that $w_1 = z^- + m q \ge 0$ and $w_2 = z^+ + m q \ge 0$ give $c_1 + \Delta_s w_1 = c_2 + \Delta_s w_2 \ge 0$. By Dhar's criterion and least action, any $c \in \mathcal{R}(G, s)$ and $w \ge 0$ with $c + \Delta_s w \ge 0$ satisfy $\operatorname{stab}(c + \Delta_s w) = c$, so $c_1 = c_2$. Stabilization preserves cosets, so the bijection is a group isomorphism.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/spanning-trees-electrical-networks-and-sandpiles/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)

## Proof depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Dhar's burning algorithm for recurrent sandpiles](dhar-burning-algorithm.md)
- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)
- [The grounded weighted Laplacian of an arc network is positive definite](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-pos-def.md)
- [Inverse positivity of M-matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/nonsingular-m-matrices/inv-nonneg.md)

## Sources

- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp and D. B. Wilson, ["Chip-firing and rotor-routing on directed graphs"](https://doi.org/10.1007/978-3-7643-8786-0_17), in *In and Out of Equilibrium 2*, Progress in Probability 60, Birkhäuser, 2008, 331–364; numbering and pages of arXiv:0801.3306v4: Definition 2.7 and Corollary 2.16 (p. 8), from Lemmas 2.13 and 2.15.
- N. L. Biggs, ["Chip-firing and the critical group of a graph"](https://doi.org/10.1023/A:1018611014097), *Journal of Algebraic Combinatorics* 9 (1999), no. 1, 25–45, Theorem 4.2 (p. 31), with the group law on p. 32.
