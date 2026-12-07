# Depth of a module with respect to an ideal

Let $R$ be a commutative ring, $I \subseteq R$ an ideal and $M$ an $R$-module. The *$I$-depth*
of $M$ (also called its *grade* with respect to $I$) is the supremum of the $n \in
\{0, 1, \ldots, \infty\}$ such that $\operatorname{Ext}^i_R(R/I, M) = 0$ for every
natural number $i < n$. It is $\infty$ when all these groups vanish. Here $M$ lies in a universe
in which $R$ is small, and $R/I$ is replaced by an isomorphic copy in that universe.

## Remarks

- This is an $\operatorname{Ext}$-vanishing definition. The cited source defines the $I$-depth of a finitely
  generated module by regular sequences (Stacks Definition 10.72.1). Over a Noetherian ring, for a finitely
  generated $M$ with $IM \ne M$, the two agree: the $I$-depth is the supremum of the lengths of $M$-regular
  sequences in $I$ (Stacks Lemma 47.11.1; [Depth is the length of a maximal regular sequence](depth-via-regular-sequences.md)).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72 (Depth), Definition 10.72.1, <https://stacks.math.columbia.edu/tag/00LI>.
- The Stacks Project, version a04446e (28 July 2026), Section 47.11 (Depth), Lemma 47.11.1, <https://stacks.math.columbia.edu/tag/0AVZ>.
