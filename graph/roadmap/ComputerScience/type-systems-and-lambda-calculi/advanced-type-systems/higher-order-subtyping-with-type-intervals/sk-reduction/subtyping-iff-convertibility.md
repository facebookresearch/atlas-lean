# Subtyping of SK encodings characterizes convertibility

For all closed SK terms $s,t$, let $E$ be their encoding as types and $\Gamma_{\rm SK}$ the fixed context with the four interval witnesses. Then

$$
\Gamma_{\rm SK}\vdash E(s)\le E(t):* \quad\Longleftrightarrow\quad s=_{\rm SK}t.
$$

The left side is one **declarative subtyping** judgment in $F^\omega_{\cdot\cdot}$ at the kind $*=\bot..\top$ of proper types. The right side is SK convertibility, not a directed reduction from $s$ to $t$.

## Depends on

- [The calculus F-omega with type intervals](../f-omega-with-type-intervals.md)
- [Convertibility of closed SK terms](sk-convertibility.md)
- [The interval context for the SK equations](interval-context.md)
- [Encoding closed SK terms as types](term-encoding.md)

## Proof depends on

- [Completeness of canonical subtyping](canonical-completeness.md)

The other source ingredients are bound projection (Fig. 4), restriction to the reduced canonical system, decoding into the order on extended SK terms, and conservativity of that order on pure SK terms (§6).

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §6, Theorem 6.1 and the proof outline, pp. 69:24–25.
