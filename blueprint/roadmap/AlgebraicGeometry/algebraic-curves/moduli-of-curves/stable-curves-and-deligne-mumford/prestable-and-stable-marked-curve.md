# Prestable and stable $n$-marked nodal curves

A prestable $n$-marked curve of arithmetic genus $g \ge 0$ over an algebraically closed field $k$ is a connected, reduced, proper $1$-dimensional $k$-scheme $C$ with at worst ordinary double points (nodes), $h^1(C, \mathcal{O}_C) = g$, and $n \ge 0$ distinct smooth closed points $p_1, \dots, p_n \in C^{\mathrm{sm}}(k)$.

Let $\nu \colon \widetilde{C} = \bigsqcup_{v \in V} C_v \to C$ be the normalization of $C$, where each irreducible component $C_v$ is a smooth projective connected curve of geometric genus $g_v = h^1(C_v, \mathcal{O}_{C_v}) \ge 0$. Call a point of $C_v$ special if it maps either to a marking $p_i$ or to a node of $C$, and let $n_v \ge 0$ denote the number of special points on $C_v$ (counting each preimage of a self-node separately). The arithmetic genus satisfies

$$g = \sum_{v \in V} g_v + |E| - |V| + 1,$$

where $|E|$ is the number of nodes of $C$.

The prestable $n$-marked curve $(C; p_1, \dots, p_n)$ is **stable** if every irreducible component $C_v$ satisfies the numerical stability inequality

$$2g_v - 2 + n_v > 0.$$

Equivalently, every smooth rational component ($g_v = 0$) carries at least $3$ special points ($n_v \ge 3$), and every smooth genus-$1$ component ($g_v = 1$) carries at least $1$ special point ($n_v \ge 1$). Summing $2g_v - 2 + n_v$ over all components yields the global Euler-characteristic stability bound

$$2g - 2 + n = \sum_{v \in V} (2g_v - 2 + n_v) > 0.$$

Over an arbitrary base scheme $S$, a family of stable $n$-marked curves of genus $g$ is a flat, proper, finitely presented morphism $\pi \colon \mathcal{C} \to S$ together with $n$ sections $\sigma_1, \dots, \sigma_n \colon S \to \mathcal{C}$ whose geometric fibres $(\mathcal{C}_{\bar s}; \sigma_1(\bar s), \dots, \sigma_n(\bar s))$ are stable $n$-marked curves of genus $g$.

## Depends on

- [Is Nodal](../../../not-yet-classified/marked-curve-stabilization/is-nodal.md)
- [Marked Family](../../../not-yet-classified/marked-curve-stabilization/marked-family.md)
- [Genus of a smooth proper curve](../../jacobians-of-curves/genus.md)

## Proof depends on

- [Is Nodal](../../../not-yet-classified/marked-curve-stabilization/is-nodal.md)
- [Marked Family](../../../not-yet-classified/marked-curve-stabilization/marked-family.md)
- [Is Stable](../../../not-yet-classified/marked-curve-stabilization/is-stable.md)
- [Genus of a smooth proper curve](../../jacobians-of-curves/genus.md)

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), §1, Definition 1.1, pp. 75–77, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), §1, Definition 1.1, pp. 161–165, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Grundlehren der mathematischen Wissenschaften 268, Springer, 2011, Chapter X, §3, pp. 96–103, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
