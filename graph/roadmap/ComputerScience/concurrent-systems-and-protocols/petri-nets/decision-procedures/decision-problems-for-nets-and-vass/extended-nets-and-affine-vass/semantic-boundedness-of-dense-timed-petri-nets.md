# Semantic boundedness of dense-timed Petri nets is undecidable

In a dense-timed Petri net, a token of age $x$ at place $p$ in a marking $M$ is *semantically live* if some finite computation $\pi$ from $M$ leaves it available for consumption. That is, at the end of $\pi$ a transition $t$ is enabled with an input arc from $p$ whose interval contains $x+\Delta(\pi)$, the token's age after the total delay of $\pi$. The token may already be consumable in $M$.

Write $L(M)$ for the submultiset of live tokens in $M$. Its size $|L(M)|$ counts occurrences, testing each token separately: the witnessing computations need not be the same.

Given the net and an initial marking $M_0$ whose tokens have nonnegative rational ages, it is undecidable whether there exists an integer $B \ge 0$ such that $|L(M)| \le B$ for every marking $M$ reachable from $M_0$.

## Depends on

- [Dense-timed Petri nets and their computations](dense-timed-petri-nets.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lossy counter machines](../../../../distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md)
- [Finiteness of reachability sets of lossy counter machines is Σ⁰₁-complete](../../../../distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md)

## Sources

- Parosh Aziz Abdulla, Pritha Mahata and Richard Mayr, "Dense-Timed Petri Nets: Checking Zenoness, Token Liveness and Boundedness", *Logical Methods in Computer Science* 3(1:1), 2007, <https://doi.org/10.2168/LMCS-3(1:1)2007>; read in [arXiv:cs/0611048v2](https://arxiv.org/abs/cs/0611048v2), Section 6.2 (counter values encoded by tokens of age zero, pp. 49, 52), Definition 7.1 and the discussion of individual tokens (p. 55), Section 8, marking size and Theorem 8.4 with its proof (pp. 56–57).
- Richard Mayr, "Undecidable problems in unreliable computations", *Theoretical Computer Science* 297(1–3), pp. 337–354, 2003, [doi:10.1016/S0304-3975(02)00646-1][mayr2003unreliable] (not read; unverified); read in the [author’s preprint of 5 December 2000][mayr2000unreliable], Definition 3 (p. 4) and Theorem 13 (pp. 9–10), on the counter boundedness problem used in Theorem 8.4.

[mayr2000unreliable]: https://homepages.inf.ed.ac.uk/rmayr/lcmtcs.ps.gz
[mayr2003unreliable]: https://doi.org/10.1016/S0304-3975(02)00646-1
