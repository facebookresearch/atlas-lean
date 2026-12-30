# Separating key agreement from one-way permutations by an oracle

This page outlines a result still to be stated: the oracle separation of secret-key agreement from one-way permutations that is attributed to Impagliazzo and Rudich. The intended oracle is a pair $(\pi, D)$. The component $\pi$ gives forward access to an independent uniform permutation of the $n$-bit strings at each length $n$, and $D$ is a fixed oracle for a $\mathsf{PSPACE}$-complete problem. The intended statement concerns one-way permutations and key agreement protocols relative to $(\pi, D)$, and the relativizing and fully black-box constructions it would rule out. Stating it needs the source's security criterion for key agreement, the first item under Expansion. This page asserts no theorem.

## Depends on

- [Key agreement with a shared oracle](oracle-protocol.md)
- [Black-box constructions and oracle separations](../../hardness-assumptions/black-box-constructions-and-oracle-separations.md)
- [One-way function families](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)
- [One-way permutation families](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-permutation.md)
- [Adaptive oracle algorithms](../../../security-games/oracle-algorithms/oracle-comp.md)
- [Query bound](../../../security-games/oracle-algorithms/is-query-bounded.md)
- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial space for decision problems](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial time with an oracle](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [NP relative to an oracle](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/npwith-oracle.md)

## Proof depends on

- [Inverting a random function on a uniform target](random-function-inversion.md)
- [Sampling a local computation consistent with a conversation](sampling-a-local-computation.md)
- [Switching lemma with the birthday bound](../../../security-games/lazy-sampling-and-the-prp-prf-switching-lemma/switching-lemma-le.md)
- [First Borel–Cantelli lemma for outer measures](../../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

- Fix the security criterion for key agreement relative to $(\pi, D)$ as the source gives it: the required agreement rate, the adversary class (efficient eavesdroppers with access to the combined oracle) and the secrecy threshold. Compare [Key-guessing security of anonymous key exchange](../../diffie-hellman-key-exchange/anonymous-and-authenticated-key-exchange/key-guessing-security-of-key-exchange.md) and [Public-key encryption and key agreement from one-way functions](../../../../../TheoryOfComputation/pseudorandomness-and-one-way-functions/open-conjectures/public-key-cryptography-from-one-way-functions.md).
- Establish almost-sure one-wayness against polynomial-query inverters with forward access, distinguishing the permutation experiment from inversion of a random function on a uniform target.
- Account for the reduction to $n$ alternating rounds with one query before each message and final queries at the parties’ respective secrets.
- For inverse-polynomial $0<\sigma<1$, verify the query count for $m=\lceil 3(n/\sigma)\ln(2n/\sigma)\rceil$ simulations per round, including the extra cost of reading the permutation on short strings.
- Prove the transfer to permutations for guessing Bob’s output, with agreement at least $1-\alpha$ and target success at least $1-\alpha-4\sigma$, averaging over the oracle and the random tapes.
- Under $\mathsf{P}=\mathsf{NP}$, account for the eavesdropper’s running time and pass from averaging over $\pi$ to breaking every polynomial-time protocol with inverse-polynomial agreement for almost every fixed $\pi$.
- Relativize the argument to $D$, using $\mathsf{P}^D=\mathsf{NP}^D$, and verify the separation with both components available to all parties.

## Sources

- S. Rudich, [*Limits on the Provable Consequences of One-way Functions*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/Archive/CSD-88-468.pdf), PhD dissertation, University of California, Berkeley, 1988 (not read; unverified).
- R. Impagliazzo and S. Rudich, [*Limits on the Provable Consequences of One-way Permutations*](https://cseweb.ucsd.edu/~russell/secret.ps), author version dated 19 September 1995 (not read; unverified).
- R. Impagliazzo and S. Rudich, *Limits on the Provable Consequences of One-way Permutations*, STOC 1989 (not read; unverified).
