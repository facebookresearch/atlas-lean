# Sampling a local computation consistent with a conversation

Assume $\mathsf{P}=\mathsf{NP}$. Fix two probabilistic polynomial-time oracle machines Alice and Bob exchanging messages. The oracle is a set of binary strings with independent fair membership bits. There is a randomized sampler for Alice with the following inputs: the input to Alice, a conversation $C$ recording the messages and their times through a given round, and a finite consistent table $E$ of oracle queries and answers.

Draw Alice’s random tape and the oracle independently, conditioning on both of the following:

- The oracle agrees with $E$.
- When fed Bob’s part of $C$, Alice produces her part of $C$ through that round.

Whenever this conditioning event has positive probability, the sampler runs in expected polynomial time and returns a computation of Alice with exactly this conditional law. The computation records her random tape up to the time bound and the queries and answers used in her run through the specified round. Bob’s incoming messages are fixed, not sampled from a new run of Bob.

## Depends on

- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [The law of the random tape](../../../security-games/asymptotic-security/tape-law.md)
- [Adaptive oracle algorithms](../../../security-games/oracle-algorithms/oracle-comp.md)
- [The random oracle model](../the-random-oracle-model.md)

## Proof depends on

- [Uniform witness generation if P equals NP](uniform-generation.md)
- [Lazy random functions are random functions](../../../security-games/lazy-sampling-and-the-prp-prf-switching-lemma/lazy-rf-map-fst.md)

## Sources

- S. Rudich, [*Limits on the Provable Consequences of One-way Functions*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/Archive/CSD-88-468.pdf), PhD dissertation, University of California, Berkeley, 1988, §2 (p. 4) for computations, §6.1 (p. 10) for the oracle, §6.3, Theorems 6.2–6.4 (pp. 13–15) for the sampler, and §§8.3–8.4 (pp. 21–22) for the distribution through a given round.
