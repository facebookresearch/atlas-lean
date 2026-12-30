# A hardmax attention head selects a whole prefix

For each integer $d\ge 2$ there is an encoder attention head with score $N(\langle Qx,Ky\rangle)$, where $Q,K$ are rational linear maps to a common Euclidean space and $N$ is a scalar feedforward network built from rational affine maps and the rectifier $u\mapsto\max\{0,u\}$. It uses hardmax, which gives equal weight to maximizing positions and zero weight to the rest. For every sequence $x_1,\ldots,x_n$ of length $n\ge 1$ with $x_j=(1,j,z_j)$ and $z_j\in\mathbb R^{d-2}$, the head at query position $i$ assigns weight $1/i$ to each key position $1\le j\le i$ and weight zero to each key position $i<j\le n$, for every $1\le i\le n$. The trailing tuple is empty if $d=2$.

## Depends on

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md)

## Proof depends on

None.

## Sources

- Marco Sälzer, Eric Alsmann and Martin Lange, "Transformer Encoder Satisfiability: Complexity and Impact on Formal Reasoning", ICLR (2025), arXiv:2405.18548v3, Appendix B, Lemma 6, p. 17.
