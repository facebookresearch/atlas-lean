# Depth of a module with respect to an ideal

Let $R$ be a commutative ring, $I \subseteq R$ an ideal and $M$ an $R$-module. The *$I$-depth*
of $M$ (also called its *grade* with respect to $I$) is the supremum of the $n \in
\{0, 1, \ldots, \infty\}$ such that $\operatorname{Ext}^i_R(R/I, M) = 0$ for every
integer $i < n$. It is $\infty$ when all these groups vanish, for instance when $M = 0$.

This is an $\operatorname{Ext}$-vanishing definition; over a Noetherian ring, for a finitely
generated $M$ with $IM \ne M$, it equals the length of a maximal $M$-regular sequence in $I$
([Depth is the length of a maximal regular sequence](depth-via-regular-sequences.md)).

## Sources

- The Stacks Project, Section 10.72 (Depth), Definition 10.72.1, <https://stacks.math.columbia.edu/tag/00LE>.
- The Stacks Project, Section 47.11 (Depth), Lemma 47.11.1, <https://stacks.math.columbia.edu/tag/0AVY>.
