# Identity element of the sandpile group

The identity of the sandpile group is the stabilization of $2 c_{\max} - \operatorname{stab}(2 c_{\max})$, where $c_{\max}$ is the maximal stable configuration.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced integer Laplacian $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$. Let $c_{\max} \in \mathbb{Z}^{\tilde{V}}$ be the maximal stable configuration, $c_{\max}(v) = \deg_G(v) - 1$. Then the identity element of the sandpile group $K(G, s)$ is

$$
e = \operatorname{stab}\bigl(2 c_{\max} - \operatorname{stab}(2 c_{\max})\bigr).
$$

## Proof idea

$\operatorname{stab}(2 c_{\max}) \le c_{\max}$, so $2 c_{\max} - \operatorname{stab}(2 c_{\max}) \ge c_{\max} \ge 0$; it lies in the zero coset modulo $\Delta_s \mathbb{Z}^{\tilde{V}}$, and its stabilization is recurrent, so by the [isomorphism with the cokernel](sandpile-group-isomorphism-and-kirchhoff-order.md) it is the identity.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)

## Proof depends on

- [Sandpile group isomorphism with the cokernel of the reduced Laplacian](sandpile-group-isomorphism-and-kirchhoff-order.md)
- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- N. L. Biggs, ["Chip-firing and the critical group of a graph"](https://doi.org/10.1023/A:1018611014097), *Journal of Algebraic Combinatorics* 9 (1999), no. 1, 25–45, Theorem 3.8.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Theorem 2.6.6 and Chapter 3, Theorem 3.1.3.
