# Dual graph assignment and finiteness of stable graphs of type $(g, n)$

Every stable $n$-marked curve $(C; p_1, \dots, p_n)$ of genus $g$ ($2g - 2 + n > 0$) determines a connected stable marked dual graph $\Gamma(C)$ whose edge and vertex counts satisfy $|E(\Gamma)| \le 3g - 3 + n$ and $|V(\Gamma)| \le 2g - 2 + n$, so the set $G_{g,n}$ of isomorphism classes of stable graphs of type $(g, n)$ is finite.

For a stable $n$-marked curve $(C; p_1, \dots, p_n)$ over an algebraically closed field $k$, its dual graph $\Gamma(C)$ is the stable graph whose vertices $V$ index the irreducible components $C_x$ (weighted by normalization genera $g(x)$), whose edges $E$ index the nodes of $C$, and whose $n$ numbered legs record the markings $p_1, \dots, p_n$ on their supporting components. For any stable graph $\Gamma = (V, H, L, g, v, \iota) \in G_{g,n}$:

1. the arithmetic genus identity $g = \sum_{x \in V} g(x) + |E| - |V| + 1$ and the half-edge sum $\sum_{x \in V} n(x) = n + 2|E|$ together with vertex stability $2g(x) - 2 + n(x) \ge 1$ yield

$$|V| \le \sum_{x \in V} (2g(x) - 2 + n(x)) = 2g - 2 + n$$

and

$$\sum_{x \in V} (3g(x) - 3 + n(x)) = 3g - 3 + n - |E| \ge 0 \quad \Longrightarrow \quad |E| \le 3g - 3 + n;$$

2. equality $|E| = 3g - 3 + n$ holds if and only if every vertex satisfies $(g(x), n(x)) = (0, 3)$, i.e., $\Gamma$ is a trivalent graph of vertex genus $0$ with $|V| = 2g - 2 + n$ vertices;
3. since $|V|$, $|E|$, and $\sum g(x) \le g$ are uniformly bounded, the set $G_{g,n}$ of isomorphism classes of stable graphs of type $(g, n)$ is finite, and every $\Gamma \in G_{g,n}$ has a finite automorphism group $\operatorname{Aut}(\Gamma)$.

## Depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Stable Graph](../../../jacobians-and-compactified-jacobians/universal-curve-stability/stable-graph.md)
- [Graph Contraction](../../../jacobians-and-compactified-jacobians/universal-curve-stability/graph-contraction.md)

## Proof depends on

- [Prestable and stable $n$-marked nodal curves](prestable-and-stable-marked-curve.md)
- [Stable Graph](../../../jacobians-and-compactified-jacobians/universal-curve-stability/stable-graph.md)
- [Graph Contraction](../../../jacobians-and-compactified-jacobians/universal-curve-stability/graph-contraction.md)

## Sources

- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XII, §10, pp. 295–303, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
- T. Graber and R. Pandharipande, *Constructions of nontautological classes on moduli spaces of curves*, Michigan Math. J. 51 (2003), Appendix A, pp. 106–108, [https://doi.org/10.1307/mmj/1049832895](https://doi.org/10.1307/mmj/1049832895).
- D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, in *Handbook of Teichmüller Theory, Volume III*, IRMA Lectures in Mathematics and Theoretical Physics 17, EMS, 2012, §1.3, pp. 673–678, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
