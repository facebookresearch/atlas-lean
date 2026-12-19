# Language reductions transfer special HVZK of Sigma protocols

Let $P'$ be a [Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md) for a relation $R'$ between statements in $X'$ and witnesses in $W'$, whose prover draws its coins uniformly from a finite nonempty set $K$. Let $R$ be a relation between statements in $X$ and witnesses in $W$, and let $g : X \to X'$ and $f : X \times W \to W'$ satisfy condition (i) of a language reduction: $R'(g(x), f(x, w))$ holds whenever $R(x, w)$ holds. The derived protocol $P$ for $R$ keeps the coins, commitments, challenges and responses of $P'$: on $(x, w)$ its prover runs the prover of $P'$ on $(g(x), f(x, w))$ with the same coins, and its verifier runs the verifier of $P'$ on $g(x)$.

If $P'$ is [perfectly special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with simulator $\mathrm{Sim}'$, then $P$ is perfectly special honest-verifier zero knowledge with the simulator $(x, e) \mapsto \mathrm{Sim}'(g(x), e)$. Condition (ii) of a language reduction, that $x$ has an $R$-witness whenever $g(x)$ has an $R'$-witness, is not needed.

## Proof sketch

For $R(x, w)$ and a challenge $e$, the [honest pair for $e$](../../zero-knowledge-proofs/challenge-transcript.md) of $P$ on $(x, w)$ is that of $P'$ on $(g(x), f(x, w))$, a pair in $R'$ by (i), so it has the distribution $\mathrm{Sim}'(g(x), e)$.

## Remarks

The source's claims beyond the statement above. Under condition (i), completeness also transfers from $P'$ to $P$: see [Derived Sigma protocols along a language reduction inherit completeness and special HVZK](../../sigma-protocol-language-reductions/sigma-protocols-along-language-reductions.md). The source writes: "The first condition ensures that Π inherits correctness and special HVZK from Π′, and the second ensures that Π inherits soundness from Π′." (Section 20.2, p. 829).

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, January 2023, <https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_6.pdf>: Section 20.2, p. 829 (language reductions, conditions (i) and (ii), and the derived Sigma protocol).
