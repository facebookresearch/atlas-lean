# Vanishing boundary integrals for triangles meeting the real axis

**Lemma (from the proof of Lebl’s Theorem 10.1.1).** Let $U\subseteq\mathbb C$ be a domain and let $F:U\to\mathbb C$ be continuous. Suppose that $\int_{\partial S}F(z)\,dz=0$ for every closed triangular region $S\subseteq U\setminus\mathbb R$, where triangle boundaries are traversed counterclockwise. Then $\int_{\partial T}F(z)\,dz=0$ for every closed triangular region $T\subseteq U$ that meets the real axis.

## Depends on

- [Is Plane Domain](../../../geometric-function-theory/univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md)
- [Real axis](../real-axis.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

None.

## Proof

If $T$ crosses the axis, cut it along $T\cap\mathbb R$. The cut gives either two triangles or a triangle and a convex quadrilateral; split any quadrilateral along a diagonal. If $T$ only touches the axis, use $T$ itself. Each piece lies in one closed half-plane, and the sum of their counterclockwise boundary integrals is the integral around $T$: the two contributions along every interior edge cancel.

For an upper piece $S$, compactness in $U$ ensures that $S+i\varepsilon$ lies in $U\setminus\mathbb R$ for all sufficiently small $\varepsilon>0$. The hypothesis and a change of variable give

$$
0=\int_{\partial(S+i\varepsilon)}F(z)\,dz
 =\int_{\partial S}F(z+i\varepsilon)\,dz.
$$

For sufficiently small $\varepsilon$, the translated boundaries lie in a compact neighborhood of $S$ contained in $U$. Uniform continuity on that neighborhood gives uniform convergence of $F(z+i\varepsilon)$ to $F(z)$ on $\partial S$. Since the boundary has finite length, its integral is zero in the limit. For a lower piece, use $S-i\varepsilon$ instead. Summing over the pieces proves the claim.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §10.1, proof of Theorem 10.1.1, p. 221 and Figure 10.1. The lemma isolates the subdivision and translation-limit argument after the boundary integrals on the translated triangles are known to vanish.
