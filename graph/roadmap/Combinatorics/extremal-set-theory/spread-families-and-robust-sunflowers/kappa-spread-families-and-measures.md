# Spread families

Let $\alpha$ be a type, let $\mathcal F$ be a finite multiset of finite subsets of $\alpha$, and let $\kappa>1$. The family $\mathcal F$ is **relatively $\kappa$-spread** if, for every finite set $S\subseteq\alpha$,

$$
\bigl|\{F\in\mathcal F:S\subseteq F\}\bigr|\le \kappa^{-|S|}\,|\mathcal F|.
$$

Occurrences are counted with multiplicity. No finiteness assumption is made on the ground type $\alpha$ itself. The empty multiset satisfies the unnormalized inequality, and the test at $S=\emptyset$ is included.

## Remarks

The source's claims beyond the statement above. A probability measure on finite subsets is relatively $\kappa$-spread when every upper event $\{T:S\subseteq T\}$ has probability at most $\kappa^{-|S|}$. For a nonempty multiset, uniform sampling from its occurrences turns the counting condition into exactly this measure condition; see [the equivalence with the uniform occurrence measure](is-rel-spread-iff-uniform-occurrence-mea.md).

## Sources

- K. Frankston, J. Kahn, B. Narayanan and J. Park, "Thresholds versus fractional expectation-thresholds", *Annals of Mathematics* 194(2) (2021), arXiv:1910.13433v2, p. 3, display (4) and the following paragraph.
