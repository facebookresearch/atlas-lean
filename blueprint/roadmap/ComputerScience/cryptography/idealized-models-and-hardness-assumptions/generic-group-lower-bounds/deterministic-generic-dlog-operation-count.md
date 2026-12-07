# Deterministic generic discrete logarithms need (√2 + o(1))√p group operations

Let $p$ be prime and $G=\langle\alpha\rangle$ a cyclic group of order $p$. Each element of $G$ is represented by a bit string through an injective identification map $\mathrm{id}:G\to\{0,1\}^n$ with $n=O(\log p)$. A generic algorithm accesses $G$ only through a black box that performs the operations identity, inverse and compose on identification strings; each call is one group operation, and the black box generates no random group elements. A generic algorithm for the discrete logarithm problem in $G$ receives $\mathrm{id}(\alpha)$ and $\mathrm{id}(x\alpha)$ and outputs $x\in\mathbb Z/p\mathbb Z$.

**Theorem.** Every deterministic generic algorithm for the discrete logarithm problem in a cyclic group of prime order $p$ uses at least $(\sqrt2+o(1))\sqrt p$ group operations: for every $\eta>0$ there is $p_0$ such that, for every prime $p\ge p_0$, every such algorithm uses at least $(\sqrt2-\eta)\sqrt p$ group operations.

## Depends on

- [Strategy](../generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/strategy.md)
- [Run](../generic-group-model-with-deeply-embedded-program/generic-group-experiments-with-random-bit-string/run.md)

## Proof depends on

- [Shoup's generic lower bound for discrete logarithms](../../lattice-post-quantum-and-advanced-encryption/hardness-assumptions/shoup-s-generic-lower-bound-for-discrete.md)

## Sources

- [Sutherland, *18.783 Elliptic Curves*, MIT, Spring 2013, Lecture 11](https://math.mit.edu/classes/18.783/2013/LectureNotes11.pdf), §11.1: the generic group model (identification map with $n=O(\log\lvert G\rvert)$, black box for identity, inverse and compose) and Corollary 11.2, p. 3, derived there from Theorem 11.1.
