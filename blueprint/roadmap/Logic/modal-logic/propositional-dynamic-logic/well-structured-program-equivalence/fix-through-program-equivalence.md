# The fixed-point test through program equivalence, and program equivalence through intersection

Consider a relational model with set of states $W$, in which programs denote binary relations on $W$: $p$ denotes $R_p$, the program $\mathsf{skip}$ denotes the identity relation on $W$, and $p \cap q$ denotes $R_p \cap R_q$. The proposition $\langle p \rangle \mathsf{T}$ is true at $a$ when $(a, b) \in R_p$ for some $b$, and $[p]\mathsf{F}$ when there is no such $b$; Boolean connectives act on truth sets. With [program equivalence](program-equivalence.md) and the [fixed-point test](fixed-point-test.md), for all programs $p$ and $q$:

1. $\mathrm{Fix}(p) = \mathrm{fix}(p) \lor [p]\mathsf{F}$;
2. $\mathrm{fix}(p) = p \bowtie \mathsf{skip}$;
3. if $R_p$ and $R_q$ are partial functions, then $p \bowtie q = \langle p \cap q \rangle \mathsf{T} \lor \neg(\langle p \rangle \mathsf{T} \lor \langle q \rangle \mathsf{T})$;

where an equation between propositions states that their truth sets are equal.

## Remarks

The source states item 3 for strict deterministic PDL with intersection: "Program equivalence can be expressed in SDIPDL as $\langle p \cap q \rangle \mathsf{T} \lor \neg(\langle p \rangle \mathsf{T} \lor \langle q \rangle \mathsf{T})$." (p. 2), and explains: "in deterministic variants of PDL, intersection can be used to express program equivalence" (p. 2). The page states it for programs that denote partial functions.

## Depends on

- [Program equivalence](program-equivalence.md)
- [The fixed-point test](fixed-point-test.md)

## Proof depends on

None.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 1, p. 2 (intersection expresses program equivalence in deterministic variants of PDL), and Section 2, pp. 2–3 (program equivalence in SDIPDL, $\mathrm{Fix}(p) = \mathrm{fix}(p) \lor [p]\mathsf{F}$, and $\mathrm{fix}$ as $p \bowtie \mathsf{skip}$).
