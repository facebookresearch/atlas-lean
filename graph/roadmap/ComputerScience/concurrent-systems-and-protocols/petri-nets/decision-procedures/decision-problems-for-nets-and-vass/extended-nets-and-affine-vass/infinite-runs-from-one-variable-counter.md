# Infinite runs of lossy four-counter machines from some first counter value are undecidable

Given a lossy counter machine with reset instructions, four counters in a specified order and initial state $q_0$, the following question is undecidable: is there some $n \in \mathbb N$, possibly zero, for which an infinite run starts at $(q_0,n,0,0,0)$? The four entries after the state are the initial counter values. The machine is given, not $n$.

## Depends on

- [Lossy counter machines with reset instructions](lossy-counter-machines-with-reset-instructions.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Lossy counter machines](../../../../distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/lossy-counter-machines.md): a reset can replace a zero test because the counter may lose its entire value just before the test.
- [Two-counter machines are universal](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Sources

- Parosh Aziz Abdulla, Pritha Mahata and Richard Mayr, "Dense-Timed Petri Nets: Checking Zenoness, Token Liveness and Boundedness", *Logical Methods in Computer Science* 3(1:1), 2007, <https://doi.org/10.2168/LMCS-3(1:1)2007>; read in [arXiv:cs/0611048v2](https://arxiv.org/abs/cs/0611048v2), Section 6.1, the equivalence of zero tests and resets under losses and Theorem 6.1 (p. 48), which credits Mayr.
- Richard Mayr, "Undecidable problems in unreliable computations", *Theoretical Computer Science* 297(1–3), pp. 337–354, 2003, [doi:10.1016/S0304-3975(02)00646-1][mayr2003unreliable] (not read; unverified); read in the [author’s preprint of 5 December 2000][mayr2000unreliable], Definition 2 (p. 3), Lemma 9 and Theorem 10 (Section 4, pp. 6–8); the variable input is in the fourth counter there.

[mayr2000unreliable]: https://homepages.inf.ed.ac.uk/rmayr/lcmtcs.ps.gz
[mayr2003unreliable]: https://doi.org/10.1016/S0304-3975(02)00646-1
