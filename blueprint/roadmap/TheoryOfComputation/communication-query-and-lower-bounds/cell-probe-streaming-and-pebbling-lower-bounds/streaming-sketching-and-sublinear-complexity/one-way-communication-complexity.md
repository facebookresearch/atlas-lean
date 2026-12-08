# One-way communication complexity

A one-way communication protocol restricts interaction to a single message sent by Alice to Bob, after which Bob outputs the answer; its worst-case deterministic and randomized costs $D^{\to}(f)$ and $R_{\varepsilon}^{\to}(f)$ model non-interactive two-party communication.

## Definition

Let $X$ and $Y$ be finite nonempty sets and let $f : \mathcal{D} \to \{0,1\}$ be a (possibly partial / promise) Boolean function defined on a nonempty domain $\mathcal{D} \subseteq X \times Y$. A *deterministic one-way protocol* of cost $c \in \mathbb{N}$ consists of an encoding map $E : X \to \{0,1\}^c$ (Alice's message) and a decoding map $G : \{0,1\}^c \times Y \to \{0,1\}$ (Bob's output). It computes $f$ if $G(E(x), y) = f(x, y)$ for all $(x, y) \in \mathcal{D}$. The *one-way deterministic complexity* $D^{\to}(f)$ is the minimum cost $c$ of such a protocol.

For $0 \le \varepsilon < 1/2$, a *public-coin one-way randomized protocol* of cost $c$ is a finitely supported probability distribution over deterministic one-way protocols of cost at most $c$ whose error probability on every promise input $(x, y) \in \mathcal{D}$ is at most $\varepsilon$. The *one-way randomized communication complexity* $R_{\varepsilon}^{\to}(f)$ is the minimum cost of such a protocol.

## Depends on

- [Public-coin randomized protocol](../../communication-complexity/randomized-communication-protocols/public-coin-protocol.md)
- [Randomized communication complexity](../../communication-complexity/randomized-communication-protocols/rand-complexity.md)

## Proof depends on

- [Public-coin randomized protocol](../../communication-complexity/randomized-communication-protocols/public-coin-protocol.md)
- [Randomized communication complexity](../../communication-complexity/randomized-communication-protocols/rand-complexity.md)

## Sources

- I. Kremer, N. Nisan, and D. Ron, "On randomized one-round communication complexity", *Computational Complexity* 8(1):21–49, 1999, [https://doi.org/10.1007/s000370050018](https://doi.org/10.1007/s000370050018).
- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 4.2, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
