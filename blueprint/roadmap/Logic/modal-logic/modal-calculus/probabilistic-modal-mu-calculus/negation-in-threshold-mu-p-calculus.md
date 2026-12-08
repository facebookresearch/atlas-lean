# Negation in the threshold μp-calculus

For any closed qualitative formula $F$ of the [threshold μp-calculus](threshold-mu-p-calculus.md), there is a closed qualitative formula $F^\partial$ whose value at each state of any countable, finitely branching chain is $1-\llbracket F\rrbracket^M(s)$.

The syntactic dual interchanges $p$ with $\neg p$, $\vee$ with $\wedge$, $\Diamond$ with $\Box$, and $\mu$ with $\nu$. It keeps variable names and commutes with probabilistic next $\bigcirc$. It applies recursively inside thresholds and interchanges the bound $({\ge},a)$ with $({>},1-a)$, and the bound $({>},a)$ with $({\ge},1-a)$.

## Depends on

- [The threshold μp-calculus](threshold-mu-p-calculus.md)

## Proof depends on

- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, p. 212 (chain hypotheses); §3, pp. 213–214 (grammar and semantics), p. 214, paragraph before Lemma 1 (closure under negation and the dual operators and bounds).
