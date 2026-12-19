# Plotkin's computability lemma for PCF with the parallel conditional

In Plotkin's $\mathcal{L}_{PA}$, use the standard interpretation with flat domains of truth values
and natural numbers and with functions preserving directed suprema. A directed set is nonempty
and contains an upper bound for each pair of its elements. Define *computability* of closed terms by type:

- At a ground type $o$ or $\iota$, a closed term $P$ is computable exactly when, for each constant $c$ of that
  type, equality of the denotations of $P$ and $c$ implies that $P$ reduces to $c$ in zero or more
  steps of $\mathcal{L}_{PA}$.
- At a function type $\sigma \to \tau$, a closed term $F$ is computable exactly when $F\,Q$ is computable
  at $\tau$ for every closed computable term $Q$ of type $\sigma$.

An open term is computable exactly when every substitution of closed computable terms of the respective
types for all its free variables gives a computable closed term.

Then all $\mathcal{L}_{PA}$ terms, open or closed, are computable at their types.

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 2, pages 225–230 (terms and semantics); Section 3, page 230 (the predicates $\mathrm{Comp}_\sigma$) and Lemma 3.3, pages 231–232; Section 4, pages 236–237 (the extension to $\mathcal{L}_{PA}$ and the additional case of the computability lemma).
