# SNARKs from Falsifiable Assumptions (Non-Black-Box)

Is there a succinct non-interactive argument of knowledge for an NP-complete language whose adaptive knowledge soundness is proved from a falsifiable assumption, necessarily by a non-black-box reduction because of the Gentry–Wichs barrier?

**Question.** Fix circuit satisfiability, the NP-complete relation $R$ of pairs $(x,w)$ in which $x$ describes a Boolean circuit and $w$ is an input it accepts, and consider [succinct arguments and SNARKs](../../../signatures-and-protocols/zero-knowledge-and-arguments/succinct-arguments-and-snarks.md) for $R$ in the common reference string model: probabilistic polynomial-time algorithms $\mathrm{Setup}(1^\lambda)\to\mathrm{crs}$, $\mathrm{Prove}(\mathrm{crs},x,w)\to\pi$ and a deterministic $\mathrm{Verify}(\mathrm{crs},x,\pi)\in\{0,1\}$, where the reference string is sampled once by $\mathrm{Setup}$ and shared by prover and verifier. The requirements are:

- (Completeness.) For every $(x,w)\in R$, $\mathrm{Verify}(\mathrm{crs},x,\mathrm{Prove}(\mathrm{crs},x,w))=1$ with probability $1-\mathrm{negl}(\lambda)$ over $\mathrm{crs}$ and the prover's coins.
- (Succinctness.) There is a polynomial $p$ with $|\pi|\le p(\lambda,\log(|x|+|w|))$, and $\mathrm{Verify}$ runs in time $p(\lambda,|x|,\log|w|)$.
- (Adaptive knowledge soundness.) For every probabilistic polynomial-time prover $P^{*}$ there is a probabilistic polynomial-time extractor $E_{P^{*}}$ such that for every auxiliary input $z\in\{0,1\}^{\mathrm{poly}(\lambda)}$,

$$
\Pr\left[\mathrm{Verify}(\mathrm{crs},x,\pi)=1\ \wedge\ (x,w)\notin R\right]\le\mathrm{negl}(\lambda),
$$

where $\mathrm{crs}\leftarrow\mathrm{Setup}(1^\lambda)$, the prover's coins $\rho$ are uniform, $(x,\pi)=P^{*}(\mathrm{crs},z;\rho)$ so that the statement is chosen after the reference string, and $w\leftarrow E_{P^{*}}(\mathrm{crs},z,\rho)$; the extractor may depend on the code of $P^{*}$ and receives the same reference string, auxiliary input and coins.

A falsifiable assumption is given by an efficient interactive challenger that decides whether an attacker wins, and states that every probabilistic polynomial-time attacker wins with probability at most negligibly above a fixed threshold. Is there such a SNARK for circuit satisfiability whose adaptive knowledge soundness is proved by a reduction to some falsifiable assumption?

A separate, weaker question replaces knowledge soundness by adaptive soundness (a SNARG): for every probabilistic polynomial-time $P^{*}$ and auxiliary input $z$, the probability that $P^{*}(\mathrm{crs},z)$ outputs $(x,\pi)$ with $x$ not in the language of $R$ and $\mathrm{Verify}(\mathrm{crs},x,\pi)=1$ is negligible. The Gentry–Wichs barrier below already applies under the weaker length bound $|\pi|\le\mathrm{poly}(\lambda)\cdot(|x|+|w|)^{o(1)}$.

## Depends on

- [Succinct arguments and SNARKs](../../../signatures-and-protocols/zero-knowledge-and-arguments/succinct-arguments-and-snarks.md)

## Proof depends on

None.

## What would settle it

A construction with a proof of adaptive knowledge soundness from a falsifiable assumption settles the question positively; by the Gentry–Wichs theorem the proof cannot be a black-box reduction if sub-exponentially hard subset-membership problems exist. A negative answer would be a separation extending that theorem to the non-black-box reductions in question, or a proof that knowledge extraction for succinct NP arguments cannot be based on any falsifiable assumption.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Gentry and Wichs show that, assuming a sub-exponentially hard subset-membership problem in NP, no black-box reduction proves adaptive soundness of a SNARG for NP from any falsifiable assumption (see [the Gentry–Wichs barrier](../../../signatures-and-protocols/batch-arguments-and-snargs-for-p/gentry-wichs-barrier.md)), and hence the same holds for SNARKs. SNARKs are known from non-falsifiable knowledge assumptions and in idealized models such as the random oracle model; SNARGs for polynomial-time computations are known from LWE (see [SNARGs for P from LWE](../../../signatures-and-protocols/batch-arguments-and-snargs-for-p/snargs-for-p-from-lwe.md)). Waters and Wu construct adaptively sound SNARGs for NP assuming sub-exponentially hard indistinguishability obfuscation, sub-exponentially hard one-way functions and polynomial hardness of discrete logarithms or factoring; that result concerns soundness, not knowledge soundness.

## Sources

- C. Gentry and D. Wichs, "Separating succinct non-interactive arguments from all falsifiable assumptions", STOC 2011, [IACR ePrint 2010/610](https://eprint.iacr.org/2010/610).
- B. Waters and D. J. Wu, "Adaptively-sound succinct arguments for NP from indistinguishability obfuscation", STOC 2024.
- M. Naor, "On cryptographic assumptions and challenges", CRYPTO 2003.
