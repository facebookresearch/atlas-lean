# Key agreement with a shared oracle

Fix a security parameter $\kappa$ given in unary as $1^\kappa$. A key agreement protocol relative to an oracle $H$ consists of two interactive probabilistic polynomial-time machines, Alice and Bob, with independent private random tapes. They exchange public messages for polynomially many rounds, using the same $H$ but making their queries privately. Alice sends the odd messages and Bob the even ones. The sender can make adaptive queries before sending a message. At the end they output strings $s_A$ and $s_B$, respectively.

The protocol has completeness at least $\rho$ if $\Pr[s_A=s_B]\ge\rho$. For a fixed oracle the probability is over the private tapes. For a random oracle it also averages over $H$, sampled independently of the tapes. A passive eavesdropper sees the public messages, can query $H$ and outputs a guess $s_E$ for $s_B$.

## Depends on

- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [The law of the random tape](../../../security-games/asymptotic-security/tape-law.md)
- [Adaptive oracle algorithms](../../../security-games/oracle-algorithms/oracle-comp.md)
- [Queries of an oracle algorithm](../../../security-games/oracle-algorithms/queries.md)

## Proof depends on

None.

## Sources

- B. Barak and M. Mahmoody, [*Merkle’s Key Agreement Protocol is Optimal: An $O(n^2)$ Attack on any Key Agreement from Random Oracles*](https://arxiv.org/pdf/0801.3669v4), arXiv:0801.3669v4, 2019, Definition 2.14 and Theorem 3.1 (p. 11), §§3.1–3.2 (pp. 11–13), for the protocol, completeness, order of moves and observation available to the eavesdropper; §1.1 (p. 3) identifies the original publication as [BMG09].
- B. Barak and M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal: An $O(n^2)$-Query Attack on Any Key Exchange from a Random Oracle*, CRYPTO 2009, pp. 374–390 (not read; unverified).
