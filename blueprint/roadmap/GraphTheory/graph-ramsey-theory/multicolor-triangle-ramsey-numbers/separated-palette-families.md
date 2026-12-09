# Separated palette families

This definition follows the openai/ten-proofs development at revision 94bc0feb. Let $\mathcal F$ be a finite set of finite subsets of a color set, and let $s$ be a natural number. The family is **separated at level $s$** if

$$
|P\setminus Q|\ge s\qquad(P,Q\in\mathcal F,\ P\ne Q).
$$

The quantifier is over ordered pairs, so the requirement applies to $Q\setminus P$ as well. It does not require $P$ and $Q$ to be disjoint. In a palette stage each member of $\mathcal F$ has size $t$ and is contained in $[N]=\{0,\ldots,N-1\}$; uniform size is a separate input, not part of the definition of separation.

## Sources

- [OpenAI, `IsPaletteSeparated`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L413-L415)
- [Separate size and separation inputs to the coloring](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1355-L1365)
