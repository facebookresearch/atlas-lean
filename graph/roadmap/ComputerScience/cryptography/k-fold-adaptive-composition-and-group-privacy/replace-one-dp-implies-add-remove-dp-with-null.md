# Replace-one differential privacy implies add/remove differential privacy for databases with null records

Let $U$ be a set and let $\bot$ be a null value that is not in $U$. Fix a number of slots $n$, privacy parameters $\varepsilon \in \mathbb{R}$ and $\delta \in [0, \infty]$, and consider padded databases $S : \{1, \dots, n\} \to U \cup \{\bot\}$. Each padded database represents the records in its non-null slots.

Call two padded databases *add/remove neighbours* if they differ in exactly one slot and that slot holds $\bot$ in one of them. Such a pair represents the removal or addition of one record.

If a mechanism $M$ on padded databases is $(\varepsilon, \delta)$-differentially private with respect to neighbouring row databases (databases that differ in at most one slot), then $M$ is $(\varepsilon, \delta)$-differentially private with respect to add/remove neighbours, with the same $\varepsilon$ and $\delta$.

## Proof sketch

Add/remove neighbours differ in exactly one slot, so they are neighbouring row databases. The privacy inequality for the larger relation therefore holds for every add/remove pair.

## Expansion

Statement prerequisites:

- [Differential privacy](../differential-privacy/differentially-private.md)
- [Neighbouring row databases](../differential-privacy/hamming-adj.md)

Proof prerequisites:

No further prerequisites: the proof uses only the two neighbouring relations and the definition of differential privacy, both linked above.

## Remarks

The source's claims beyond the statement above. Steinke notes that padding cannot model an addition or removal if the mechanism rejects null records (Chapter 3, §3.6.2, p. 123; §6.2, p. 42 of the preprint).

## Sources

- T. Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*, Chapter 3 of F. Fioretto and P. Van Hentenryck (eds.), *Differential Privacy in Artificial Intelligence: From Theory to Practice*, now Publishers, 2025, §3.6.2, pp. 122–123, <https://doi.org/10.1561/9781638284772>.
- Preprint version: arXiv:2210.00597v4 (2022), §6.2, p. 42, <https://arxiv.org/abs/2210.00597v4>.
