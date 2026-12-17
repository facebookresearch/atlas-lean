# A hardmax attention head selects an affine target position

Fix an integer $d\ge 2$ and an affine function $f:\mathbb R^d\to\mathbb R$ with rational coefficients. There is an encoder attention head with score $N(\langle Qx,Ky\rangle)$, where $Q,K$ are rational linear maps to a common Euclidean space and $N$ is a scalar feedforward network built from rational affine maps and the rectifier $u\mapsto\max\{0,u\}$. The head uses identity values and hardmax, which gives equal weight to maximizing positions and zero weight to the rest. For every sequence of length $n\ge 1$ with $x_j=(1,j,z_j)$, $z_j\in\mathbb R^{d-2}$, at each query position $i$ with $f(x_i)\in\mathbb Z$ the head returns $x_s$, where $s=\min\{n,\max\{1,f(x_i)\}\}$. Here $1\le i,j\le n$, and the trailing tuple is empty if $d=2$.

## Depends on

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md)

## Proof depends on

None.

## Sources

- Marco Sälzer, Eric Alsmann and Martin Lange, "Transformer Encoder Satisfiability: Complexity and Impact on Formal Reasoning", ICLR (2025), arXiv:2405.18548v3, Appendix B, proof of Lemma 2 and the predecessor, successor, and vertical-step heads in the proof of Theorem 1, p. 17.
