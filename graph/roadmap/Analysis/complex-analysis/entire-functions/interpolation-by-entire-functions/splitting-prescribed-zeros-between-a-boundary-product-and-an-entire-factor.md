# Splitting prescribed zeros between a boundary product and an entire factor

Let $U\subsetneq\mathbb C$ be open, and list prescribed zeros in $U$, repeating each point according to its finite positive multiplicity. Suppose the distinct points have no accumulation point in $U$. Write $C=\mathbb C\setminus U$ and $d(z)=\inf_{w\in C}|z-w|$. Put a listed point $a$ in the first subsequence if

$$d(a)<\frac{1}{1+|a|},$$

and in the second otherwise. All occurrences of a given point go into the same subsequence.

If the first subsequence $(b_j)$ is infinite, choose $p_j\in C$ nearest to $b_j$. Then $|b_j-p_j|\to0$, and on every nonempty compact $K\subset U$ the rational functions used as arguments of the boundary factors tend uniformly to zero:

$$\sup_{z\in K}\left|\frac{b_j-p_j}{z-p_j}\right|\le\frac{d(b_j)}{\min_{z\in K}d(z)}\longrightarrow0.$$

If the second subsequence is infinite, its moduli tend to infinity. Thus this part of the zero list has no finite accumulation point even in the whole plane, as required for the entire factor in the Weierstrass construction.

## Depends on

- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): the distance is Euclidean and the complement is nonempty.
- [Multiplicity of a root of $f = w$](../value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md): multiplicity records how often a point occurs in the prescribed list.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact sets here lie inside the open set, not merely in its closure.

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): closed bounded discs are compact. A nearest point to $b_j$ exists: intersect $C$ with the closed disc centered at $b_j$ through any one point of $C$. This compact intersection contains a minimizer of distance; points outside that disc are farther away.
- [Every infinite subset of a compact space has a limit point](../../../../Topology/compactness/compact-implies-limit-point-compact.md): for any $R<\infty$ and $\varepsilon>0$, the points with $|z|\le R$ and $d(z)\ge\varepsilon$ lie in a compact subset of $U$, by continuity of $d$. Only finitely many prescribed points lie there, even when their finite repetitions are counted. For a first-subsequence point with $d(a)\ge\varepsilon$, the strict cutoff forces $|a|<1/\varepsilon-1$. For a second-subsequence point with $|a|\le R$, the complementary inequality forces $d(a)\ge 1/(1+R)$. These are the two required finiteness statements.
- [The distance to a nonempty set vanishes exactly on its closure](../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): $d(z)>0$ for $z\in U$ because $C$ is closed.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): $d$ has a positive minimum on $K$. Since $p_j\in C$, each denominator has modulus at least that minimum; the numerator has modulus $d(b_j)$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=205), v1.10 (November 5, 2026), §8.2.3, proof of Theorem 8.2.7, printed pp. 205–206: the strict distance cutoff on p. 205, then Figure 8.1, the compact-set estimate for the nearest-point factors, and the escaping subsequence on [p. 206](https://www.jirka.org/ca/ca.pdf#page=206).
