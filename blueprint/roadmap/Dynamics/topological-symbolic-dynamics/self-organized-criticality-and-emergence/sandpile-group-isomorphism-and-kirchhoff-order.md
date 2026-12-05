# Sandpile group isomorphism and Kirchhoff spanning-tree order

On a finite connected simple graph $G$ with sink $s$ and $\tilde{V} = V \setminus \{s\}$, each coset of $\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$ contains a unique recurrent sandpile configuration. Thus the sandpile group $K(G, s)$ is isomorphic to $\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$ and has order $\tau(G)$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced integer Laplacian $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$.

1. (**Unique recurrent representative per coset.**) Every equivalence class $[x] \in \mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$ contains exactly one recurrent configuration $c \in \mathcal{R}(G, s)$.
2. (**Group isomorphism.**) Sending $c \in \mathcal{R}(G, s)$ to its coset $c + \Delta_s \mathbb{Z}^{\tilde{V}}$ gives a group isomorphism from $K(G, s)$ onto $\mathbb{Z}^{\tilde{V}} / \Delta_s \mathbb{Z}^{\tilde{V}}$, and since this quotient is isomorphic to $\mathbb{Z}^V_0 / L \mathbb{Z}^V$ (zero-sum sublattice modulo the full Laplacian $L$), the isomorphism class of $K(G, s)$ does not depend on the choice of sink $s \in V$, and the identity element of $K(G, s)$ is

    $$
    e = \operatorname{stab}\bigl(2 c_{\max} - \operatorname{stab}(2 c_{\max})\bigr).
    $$

3. (**Kirchhoff order formula.**) The number of recurrent configurations equals the determinant of the reduced Laplacian and the number of spanning trees of $G$:

    $$
    \bigl|\mathcal{R}(G, s)\bigr| = \bigl|K(G, s)\bigr| = \det(\Delta_s) = \tau(G).
    $$

## Proof idea

Because $\Delta_s^{-1} \ge 0$, the nonnegative integer vector $q = \operatorname{adj}(\Delta_s)\mathbf{1}$ satisfies $\Delta_s q = \det(\Delta_s)\mathbf{1} > 0$. For any $x \in \mathbb{Z}^{\tilde{V}}$, choosing $m \in \mathbb{Z}_{\ge 1}$ large makes $y = x + m \Delta_s q \ge c_{\max}$, so $\operatorname{stab}(y)$ lies in $\mathcal{R}(G, s)$ and in the coset $x + \Delta_s \mathbb{Z}^{\tilde{V}}$. For uniqueness, if $c_1, c_2 \in \mathcal{R}(G, s)$ satisfy $c_1 - c_2 = \Delta_s z$ ($z \in \mathbb{Z}^{\tilde{V}}$), write $z = z^+ - z^-$ with $z^+, z^- \ge 0$ and add $m \Delta_s q$ to both sides of $c_1 + \Delta_s z^- = c_2 + \Delta_s z^+$ so both $w_1 = z^- + m q \ge 0$ and $w_2 = z^+ + m q \ge 0$ make $c_1 + \Delta_s w_1 = c_2 + \Delta_s w_2 \ge 0$. By Dhar's no-forbidden-subconfiguration criterion and least action, any $c \in \mathcal{R}(G, s)$ and $w \ge 0$ with $c + \Delta_s w \ge 0$ satisfy $\operatorname{stab}(c + \Delta_s w) = c$; stabilizing both sides therefore yields $c_1 = c_2$. For the identity element, $\operatorname{stab}(2 c_{\max}) \le c_{\max}$ implies $2 c_{\max} - \operatorname{stab}(2 c_{\max}) \ge c_{\max} \ge 0$, which lies in the zero coset modulo $\Delta_s \mathbb{Z}^{\tilde{V}}$ and stabilizes to the unique recurrent representative $e$. Because stabilization preserves cosets modulo $\Delta_s \mathbb{Z}^{\tilde{V}}$, this bijection is a group isomorphism. By Smith normal form of $\Delta_s$ and Kirchhoff's matrix-tree theorem, the quotient has order $|\det(\Delta_s)| = \det(\Delta_s) = \tau(G)$.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Number of spanning trees](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/num-spanning-trees.md)

## Proof depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Dhar's burning algorithm for recurrent sandpiles](dhar-burning-algorithm.md)
- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)
- [Kirchhoff's matrix-tree theorem](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/kirchhoff-matrix-tree.md)
- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- N. L. Biggs, ["Chip-firing and the critical group of a graph"](https://doi.org/10.1023/A:1008729400863), *Journal of Algebraic Combinatorics* 9 (1999), no. 1, 25–45, Theorem 3.8.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315152080), CRC Press, 2018, Chapter 2, Theorem 2.6.6 and Chapter 3, Theorem 3.1.3.
