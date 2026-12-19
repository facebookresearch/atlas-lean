# Domains of holomorphy are holomorphically convex

**Theorem (Cartan–Thullen; Lebl, §2.6, Theorem 2.6.3(i) ⇒ (iii)).** Let $U\subseteq\mathbb C^n$ be a domain of holomorphy, where $n\geq 1$. Then $U$ is holomorphically convex.

## Depends on

- [Domain of holomorphy in complex coordinate space](domain-of-holomorphy.md)
- [Holomorphically convex domain](../is-pseudoconvex-domain.md)

## Proof depends on

- [Holomorphic hull in a domain](../cartan-thullen-criterion/relative-holomorphic-hull.md): Transfers bounds on holomorphic Taylor coefficient functions from a compact set to its hull.
- [Analytic At of differentiable On of mem nhds](../../holomorphic-functions-of-several-variables-are-a/analytic-at-of-differentiable-on-of-mem.md): Supplies local analyticity at the expansion center.
- [Eventually has Sum taylor Coeff](../../rings-of-convergent-power-series/eventually-has-sum-taylor-coeff.md): Identifies the Taylor sum with the original function near the center.

## Proof

Fix a nonempty compact set $K\subset U$. The coordinate functions in the hull inequalities show that $\widehat K_U$ is bounded, and the hull is closed relative to $U$ because each defining inequality is a closed condition there. Thus relative compactness in $U$ is equivalent to compactness of the hull itself. If it were not compact, its closure in $\mathbb C^n$ would therefore contain a point $b\in\partial U$.

For $R>0$, write $\Delta_R(w)$ for the open polydisc centered at $w$ with radius $R$ in each coordinate. Choose $R$ small enough that the union of the closed polydiscs of radius $R$ centered at points of $K$ is a compact subset of $U$. This is possible by compactness of $K$ and openness of $U$. Since $b$ is in the closure of the hull, choose $p\in\widehat K_U$ close enough to $b$ that $b\in\Delta_R(p)$.

For any holomorphic $f$ on $U$, let $M$ be the maximum of $|f|$ on that union of closed polydiscs. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)\in\mathbb N_0^n$, put $|\alpha|=\alpha_1+\cdots+\alpha_n$. The coefficient $a_\alpha(w)$ of the Taylor monomial $(z-w)^\alpha$ is holomorphic in $w$, since it is a constant multiple of a holomorphic derivative of $f$. The polydisc Cauchy estimates give $|a_\alpha(w)|\leq M R^{-|\alpha|}$ for $w\in K$. By the hull inequality the same bound holds at $p$. The Taylor series at $p$ therefore converges locally uniformly on $\Delta_R(p)$ by comparison with a product of geometric series.

The resulting holomorphic function agrees with $f$ near $p$ by Taylor representation. On a fixed smaller polydisc centered at $p$ and contained in $U\cap\Delta_R(p)$, the identity theorem gives agreement throughout. Thus the same larger polydisc $\Delta_R(p)$ extends every holomorphic function on $U$ from a common open subset of $U$, even though it contains $b\notin U$. This contradicts the definition of a domain of holomorphy. Hence the hull is compact.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.6, Definition 2.6.1, p. 98; Theorem 2.6.3, pp. 100–101, specifically the Cauchy-estimate argument for (i) ⇒ (ii) and the compactness conclusion (ii) ⇒ (iii).
