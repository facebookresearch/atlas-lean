# Forbidden labels for the four synchronization tests

Fix the [left query $Q_1$ of the Post correspondence encoding](left-query-of-the-post-correspondence-encoding.md). Its four synchronization conditions compare the two index arms, the index arm with the upper-word arm, the lower-word arm with the hatted index arm, and the two word arms. They test, respectively, agreement of the tile indices, the upper words selected by those indices, the lower words selected by the hatted indices, and the underlying concatenated letters. Each condition also prescribes identifications and distinctions between variables on the two expanded arms: agreement of the strings alone is not its definition. The conditions meant here are (1)–(4) in Appendix D of the source.

For each condition $T$, let $K_T,M_T$ be its two finite languages in the displays preceding Claim D.1. For every [atom-injective expansion](atom-injective-quotients-of-expansions.md) $F$ of $Q_1$, the condition $T$ holds on $F$ if and only if $F$ contains neither a simple cycle with label in $K_T$ nor a simple path with label in $M_T$. Here the atoms of $F$ are the labeled edges of its graph. An expansion is *well-formed* when all four conditions hold.

For example, for the two index arms, write $I=\{I_1,\ldots,I_\ell\}$ and use the marker notation of the left query. With $+$ for union and juxtaposition for concatenation, the two languages are

$$
\begin{aligned}
K_{I\widehat I}&=I\widehat I+h_\infty\widehat I+I\widehat{h_\infty},\\
M_{I\widehat I}&=\bigcup_{i\ne j}\{I_i\widehat{I_j}\}
 +\widehat I h+\widehat h I+h I\widehat I\widehat h+c\widehat c
 +h_\infty\widehat I+I\widehat{h_\infty}.
\end{aligned}
$$

The last two terms in each language are the end-marker cases, which are not shown in the shorter illustration in §5.

## Depends on

- [The left query of the Post correspondence encoding](left-query-of-the-post-correspondence-encoding.md)
- [Atom-injective expansions](atom-injective-quotients-of-expansions.md)
- [Graph databases, simple paths and simple cycles](crpqs-under-injective-semantics.md)

## Proof depends on

None beyond the four explicit tests and their label languages in the construction.

## Expansion

The four tests are separate proof obligations. For each one, give the source's indexed word pattern, its equalities and inequalities between positions, and its two forbidden-label languages, then check both directions of the corresponding item of Claim D.1. The terminal markers used to enforce equal lengths are part of the construction.

## Sources

- Diego Figueira and Miguel Romero, [“Conjunctive Regular Path Queries under Injective Semantics”](https://doi.org/10.1145/3584372.3588664), PODS 2023, pp. 231–240. [arXiv:2304.06232v1](https://arxiv.org/abs/2304.06232v1), §5 (interpretation of the four conditions) and Appendix D (numbered definition of well-formedness, the eight forbidden-label languages, and Claim D.1).
