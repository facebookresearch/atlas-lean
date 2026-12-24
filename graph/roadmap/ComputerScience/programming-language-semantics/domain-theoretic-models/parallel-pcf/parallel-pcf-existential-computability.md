# Computability of terms in PCF with the parallel conditional and the existential

Consider Plotkin's $\mathcal{L}_{PA+\exists}$, which adds the continuous existential
$\exists : (\iota \to o) \to o$ to PCF with the parallel conditional. Use the standard
interpretation with flat ground domains and functions preserving directed suprema.

Define computability for terms of this extended language as follows:

- A closed term of ground type $o$ (truth values) or $\iota$ (natural numbers) is computable
  exactly when it reduces in zero or more steps to each constant of its type whose denotation
  equals its own.
- A closed term $F$ of type $\sigma \to \tau$ is computable exactly when $F\,Q$ is computable
  at $\tau$ for every closed computable $Q$ of type $\sigma$.
- An open term is computable exactly when substituting closed computable terms of matching
  types for all its free variables always gives a computable closed term.

Every term of $\mathcal{L}_{PA+\exists}$ is computable, including the constant $\exists$.

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)
- [Plotkin's definability theorem](../plotkin-s-definability-theorem.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 3, the computability predicates on page 230 and Lemma 3.3 on pages 231–232; Section 4, the parallel conditional case on page 237; Section 5, pages 250–251 (the existential and its interpretation) and page 254 (the reduction rules and the extension of the computability lemma).
