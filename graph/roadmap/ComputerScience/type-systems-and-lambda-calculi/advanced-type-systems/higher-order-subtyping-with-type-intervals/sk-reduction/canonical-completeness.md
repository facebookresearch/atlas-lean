# Completeness of canonical subtyping

Let $\Gamma$ be a context, $A,B$ types and $J$ a kind of $F^\omega_{\cdot\cdot}$. Suppose that declarative subtyping derives $\Gamma\vdash_d A\le B:J$. Let $\Delta=\operatorname{nf}(\Gamma)$ be the context obtained by normalizing each binding in its normalized prefix, and let $\operatorname{nf}_\Delta$ be type and kind normalization in that context (Fig. 6). Then the following **checked canonical subtyping** judgment is derivable:

$$
\Delta\vdash_c \operatorname{nf}_\Delta(A)\le \operatorname{nf}_\Delta(B)
\Leftrightarrow \operatorname{nf}_\Delta(J).
$$

The symbol $\Leftrightarrow$ reads “checked at the kind”; it is part of the judgment, not a logical equivalence.

## Depends on

- [The calculus F-omega with type intervals](../f-omega-with-type-intervals.md)

Type and kind normalization in a normalized context (Fig. 6) and checked canonical subtyping (Fig. 8).

## Proof depends on

Declarative validity (§3.3), weak commutativity of normalization with substitution (§4.4), and hereditary substitution for the canonical judgments (Lemma 5.2).

## Expansion

Add two statement-prerequisite pages: one defining normalization of types and kinds in a normalized context (Fig. 6), and one defining the checked canonical subtyping judgment (Fig. 8). Link both under `Depends on`.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, [“A Theory of Higher-Order Subtyping with Type Intervals”](https://doi.org/10.1145/3473574), *Proc. ACM Program. Lang.* 5 (ICFP), article 69 (2021), §5.1.2, Lemma 5.3(2), p. 69:23; §§4–5, Figs. 6 and 8, for normalization and the checked judgment.
