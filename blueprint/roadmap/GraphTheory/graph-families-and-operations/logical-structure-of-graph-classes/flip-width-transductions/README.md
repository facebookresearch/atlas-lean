# Flip-width under first-order interpretations and transductions

A first-order formula can make distant vertices adjacent. Nevertheless, if the formula has quantifier rank $q$, then the radius-$r$ flip-width of the graph it defines on a $c$-colored graph $G$ is at most $T_q(c\,\mathrm{fw}_{2^q r}(G))$, for a computable function $T_q$ depending only on $q$. Here $r,c\ge 1$, each vertex has one of the $c$ colors, and flip-width on the input ignores colors. Distinct vertices are joined if the formula holds in either order. At rank zero one can take $T_0(k)=k$.

## Idea

The flipper does not have to preserve every edge of the interpreted graph. It suffices to remove the edges that would let the runner travel too far in the input game. Locality makes that possible: on pairs farther apart than $2^q$ in an input flip, the new adjacency is determined by the two vertices' labels. Flipping whole pairs of label classes then removes all such edges at once. An output move of $r$ steps now costs at most $2^q r$ input steps.

## Statements

- [Flip-width bound for first-order interpretations](interpretation-bound.md)
- [Transferring a flipper strategy along short paths](strategy-transfer.md)
- [The quantifier-free interpretation bound](quantifier-free-bound.md)
- [Locality on distant pairs of colored vertices](distant-pair-locality.md)
- [Closure of bounded flip-width under transductions](transduction-closure.md)
- [Radius-one flip-width is unbounded on finite graphs](unbounded-radius-one-width.md)
- [Bounded flip-width implies monadic dependence](monadic-dependence.md)

## Consequences and limits

For example, a transduction of a class of bounded expansion has bounded flip-width: the input class already has [bounded flip-width](../bounded-flip-width-contains-bounded-expansion-and-twin-width.md). Toruńczyk's Conjecture 10.7 asks whether monadic dependence is equivalent to the weaker property of *almost bounded flip-width*: for every finite radius $r$ and every $\varepsilon>0$, every $n$-vertex induced subgraph of a member has radius-$r$ flip-width $O_{r,\varepsilon}(n^\varepsilon)$.

## Sources

- Szymon Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045. Numbering follows the full version, arXiv:2302.00352v3: Theorem 8.2, Corollaries 8.3–8.5, Appendix H, and Conjecture 10.7.
