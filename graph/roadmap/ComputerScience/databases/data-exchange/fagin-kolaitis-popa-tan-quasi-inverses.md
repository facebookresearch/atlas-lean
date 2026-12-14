# Fagin-Kolaitis-Popa-Tan: quasi-inverses of schema mappings

Quasi-inverses relax inverses of schema mappings by identifying ground source instances with the same solutions; a mapping given by st-tgds has one exactly when a relaxed subset property holds, every LAV mapping has one, and the full mapping E(x,z), E(z,y) to F(x,y) has none.

**Theorem (Fagin, Kolaitis, Popa and Tan, 2008).** Let $M$ be a schema mapping from $\mathbf S$ to $\mathbf T$ specified by a finite set of st-tgds, with $\mathrm{Sol}_M(I)$ the set of target instances $J$ such that $(I, J)$ satisfies them, and consider ground source instances (finite, over constants). Write $I_1 \sim_M I_2$ if $\mathrm{Sol}_M(I_1) = \mathrm{Sol}_M(I_2)$. For a binary relation $R$ on ground source instances let

$$
R[\sim_M, \sim_M] = \{(I_1, I_2) : \exists I_1', I_2' \ (I_1 \sim_M I_1' \wedge I_2 \sim_M I_2' \wedge (I_1', I_2') \in R)\} .
$$

Let $\mathrm{Id} = \{(I_1, I_2) : I_1 \subseteq I_2\}$. A mapping $M'$ from $\mathbf T$ to $\mathbf S$ is a *quasi-inverse* of $M$ if $(M \circ M')[\sim_M, \sim_M] = \mathrm{Id}[\sim_M, \sim_M]$, where $M \circ M'$ is restricted to pairs of ground source instances. $M$ has the *$(\sim_M, \sim_M)$-subset property* if, for all ground $I_1, I_2$ with $\mathrm{Sol}_M(I_2) \subseteq \mathrm{Sol}_M(I_1)$, there are ground $I_1' \sim_M I_1$ and $I_2' \sim_M I_2$ with $I_1' \subseteq I_2'$. Then:

1. $M$ has a quasi-inverse if and only if it has the $(\sim_M, \sim_M)$-subset property;
2. every LAV mapping (each st-tgd has exactly one source atom on its left-hand side) has a quasi-inverse;
3. the mapping $M_2$ from $\{E\}$ to $\{F\}$ specified by the single full st-tgd $E(x, z) \wedge E(z, y) \to F(x, y)$ has no quasi-inverse.

## Expansion

Item 1 generalizes Fagin's subset-property characterization of inverses, the canonical construction of the reverse mapping being carried out modulo $\sim_M$. For item 2, a LAV mapping is shown to satisfy the relaxed subset property by analysing which source atoms are recoverable from their images. For item 3, $J \in \mathrm{Sol}_{M_2}(I)$ iff $F^J$ contains the set $P(I)$ of pairs $(x, y)$ joined by an $E$-path of length two in $I$, so $\mathrm{Sol}(I_2) \subseteq \mathrm{Sol}(I_1)$ iff $P(I_1) \subseteq P(I_2)$, and $I \sim I'$ iff $P(I) = P(I')$. Take $I_1 = \{E(a, b), E(b, c)\}$ and $I_2 = \{E(a, a), E(a, c)\}$, so $P(I_1) = \{(a, c)\} \subseteq P(I_2) = \{(a, a), (a, c)\}$. Any $I_1' \sim I_1$ contains $E(a, m), E(m, c)$ for some $m \notin \{a, c\}$ (if $m = a$ it would yield $(a, a)$, if $m = c$ it would yield $(c, c)$). Any $I_2' \supseteq I_1'$ with $P(I_2') = P(I_2)$ needs an $E$-path $a \to n \to a$: if $n = a$ then $E(a, a), E(a, m)$ yield $(a, m) \notin P(I_2)$, and if $n \ne a$ then $E(n, a), E(a, m)$ yield $(n, m) \notin P(I_2)$. So the relaxed subset property fails.

Key unstated prerequisites needed before this node is ready for formalization:

- Data-exchange equivalence of ground source instances and the closure $R[\sim_M, \sim_M]$ of a relation.
- The relaxed subset property and its relation to Fagin's subset property for inverses.
- Characterization of the solutions of the path-of-length-two mapping by the set of length-two paths.

## Depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Fagin: inverses of schema mappings](fagin-inverse-schema-mappings.md)

## Proof depends on

- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Fagin: inverses of schema mappings](fagin-inverse-schema-mappings.md)

## Sources

- R. Fagin, P. G. Kolaitis, L. Popa and W.-C. Tan, "Quasi-inverses of schema mappings", ACM Transactions on Database Systems 33(2) (2008), Article 11, [doi:10.1145/1366102.1366108](https://doi.org/10.1145/1366102.1366108) (characterization of existence, existence for LAV mappings, non-existence for some full mappings and the language of quasi-inverses, stated in the abstract).
