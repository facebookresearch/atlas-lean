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

- A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp and D. B. Wilson, ["Chip-firing and rotor-routing on directed graphs"](https://doi.org/10.1007/978-3-7643-8786-0_17), in *In and Out of Equilibrium 2*, Progress in Probability 60, Birkhäuser, 2008, 331–364; numbering and pages of arXiv:0801.3306v4, §2, p. 8, the paragraph after Corollary 2.16: "the identity element is given by $I = (\sigma - \sigma^\circ)^\circ$" with $\sigma = 2\delta - 2$, that is $2 c_{\max}$.
