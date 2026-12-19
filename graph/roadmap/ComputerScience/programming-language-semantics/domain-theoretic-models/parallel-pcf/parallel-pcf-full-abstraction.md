# Full abstraction of PCF with the parallel conditional

Let $M$ and $N$ be any terms of the same type $\sigma$ in Plotkin's $\mathcal{L}_{PA}$.
They may have free variables. Write $M \sqsubseteq_{PA} N$ exactly when, for every context $C$ of this
language making both $C[M]$ and $C[N]$ closed terms of ground type, every constant reached
by $C[M]$ in finitely many reductions is also reached by $C[N]$. The context is a term with
a hole of type $\sigma$; it may bind free variables of the term placed there. Observations
are truth values at type $o$ and numerals at type $\iota$. Write $M \simeq_{PA} N$ for
approximation in both directions.

Let $\mathcal{A}_{PA}[\![M]\!](\rho)$ denote the value of $M$ in the standard interpretation
under an environment $\rho$ assigning each variable an element of its type's domain.
The domain order $\sqsubseteq$ is flat at ground types (only the least element lies strictly
below another element) and pointwise on functions preserving directed suprema.

The standard interpretation is fully abstract:

$$
M \sqsubseteq_{PA} N
\quad\Longleftrightarrow\quad
\forall \rho,\quad \mathcal{A}_{PA}[\![M]\!](\rho) \sqsubseteq \mathcal{A}_{PA}[\![N]\!](\rho).
$$

Operational equivalence also agrees with equality of denotations:

$$
M \simeq_{PA} N
\quad\Longleftrightarrow\quad
\forall \rho,\quad \mathcal{A}_{PA}[\![M]\!](\rho) = \mathcal{A}_{PA}[\![N]\!](\rho).
$$

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)

## Proof depends on

- [Computational adequacy for PCF with the parallel conditional](parallel-pcf-adequacy.md)
- [Finite elements are definable in PCF with the parallel conditional](../finite-elements-are-definable-with-parallel.md)

## Background

- [The Scott model of PCF is not fully abstract](../the-scott-model-of-pcf-is-not-fully-abstract.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 2, pages 225–230 (contexts, evaluation, domains and environments); Section 4, pages 233–234 (the two preorders, equivalences and Theorem 4.1), pages 236–237 (the parallel language and the analogue of Theorem 3.1), Theorem 4.3(1) and (2) on page 237 and its proof on page 240.
