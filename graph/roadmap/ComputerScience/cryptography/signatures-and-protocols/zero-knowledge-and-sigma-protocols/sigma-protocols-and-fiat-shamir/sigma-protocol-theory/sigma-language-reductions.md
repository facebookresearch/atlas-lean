# Language reductions transfer soundness of Sigma protocols

A Sigma protocol derived from another along a statement map and a witness map inherits completeness and special honest-verifier zero knowledge when the maps preserve the relation, and inherits every statistical soundness bound when the statement map reflects membership in the language. A specially sound protocol has soundness error at most $1/|C|$, and so has every derived protocol whose statement map reflects membership.

Let $\Pi'$ be a [Sigma protocol](../../zero-knowledge-proofs/sigma-protocol.md) with relation $\mathcal R'$, statements in $Y'$, witnesses in $W'$, and prover coins and challenges uniform on finite nonempty sets, the challenges in $C$. Let $\mathcal R$ be a relation between statements $y \in Y$ and witnesses $x \in W$, $g : Y \to Y'$ a statement map and $f : W \times Y \to W'$ a witness map. The [derived protocol](../../sigma-protocol-language-reductions/derive.md) $\Pi$ has relation $\mathcal R$ and runs the prover of $\Pi'$ on $(g(y), f(x, y))$ and the verifier of $\Pi'$ on $g(y)$.

**Theorem.**

1. If $(f(x, y), g(y)) \in \mathcal R'$ whenever $(x, y) \in \mathcal R$ (condition (i)), then:
   - $\Pi$ is [complete](../../zero-knowledge-proofs/complete.md) whenever $\Pi'$ is;
   - for every per-challenge simulator $S$ for $\Pi'$, if $\Pi'$ is [perfectly special honest-verifier zero knowledge](../../zero-knowledge-proofs/special-hvzk.md) with $S$, then $\Pi$ is so with the simulator $(y, e) \mapsto S(g(y), e)$.
2. If every $y$ such that $g(y)$ has a witness for $\mathcal R'$ has a witness for $\mathcal R$ (condition (ii)), then for every real $\varepsilon$, $\Pi$ is [statistically sound](statistically-sound.md) with error $\varepsilon$ whenever $\Pi'$ is.
3. If $\Pi'$ is [specially sound](../../zero-knowledge-proofs/special-sound.md) with some extractor, then $\Pi'$ is statistically sound with error $1/|C|$, and under condition (ii) so is $\Pi$.

Statistical soundness quantifies over every cheating prover with finite nonempty uniform coins and arbitrary commitment and response functions, with no computational bound.

## Sources

- Dan Boneh and Victor Shoup, "A Graduate Course in Applied Cryptography", Version 0.6, 2023.
