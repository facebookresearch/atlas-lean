# Witness independence of a Sigma protocol

Let $\Pi$ be a [Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md) for a relation $R$ between statements $x$ and witnesses $w$. If $\Pi$ uses a system parameter, fix one value of it; the experiment and the definition below are at that value. For an adversary $A$ and a pair $(x, w)$ with $R(x, w)$, the *witness-independence experiment* for $(x, w)$ runs as follows. The adversary receives the statement $x$. It then interacts with several instances of the honest prover of $\Pi$ on $(x, w)$, each running on fresh random coins, independent of the coins of the other instances and of the adversary's own random choices, in which the experiment carries out the provers' computations while the adversary plays the verifier's part without having to follow the verifier's protocol. The interactions may be concurrent: each challenge the adversary sends may depend on the commitments and responses that all prover instances have output so far. At the end the adversary outputs a value $s$ in a finite set $S_A$, which may depend on $A$. Write $\theta_A(x, w, s)$ for the probability that $A$ outputs $s$ in the experiment for $(x, w)$.

The protocol $\Pi$ is *witness independent* if for every adversary $A$, every statement $x$, every two witnesses $w$ and $w'$ of $x$ and every $s \in S_A$,

$$
\theta_A(x, w, s) = \theta_A(x, w', s).
$$

The adversary need not be efficient. When the protocol uses a system parameter, which may itself be generated at random, the protocol is witness independent when this holds at every value of the parameter. A statement with at most one witness puts no condition on $\Pi$, so every Sigma protocol for a relation in which each statement has at most one witness is witness independent.

## Remarks

The source's claims beyond the statement above. The source notes that the property is of interest only when a statement has more than one witness (Boneh and Shoup, version 0.6, Section 19.8, p. 789). Fact 19.20 (p. 790) restates it for a key generation algorithm that outputs a statement with a witness: if the protocol is witness independent and the experiment is run on that pair, then conditioned on the statement, the witness and the adversary's output are independent random variables.

## Depends on

- [A Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md)

## Proof depends on

None.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>, Section 19.8.1, Attack Game 19.3 and Definition 19.8, p. 790
- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.4, September 2017, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf>, Section 19.8.1, Attack Game 19.3 and Definition 19.8, p. 691
