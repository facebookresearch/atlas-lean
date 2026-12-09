# Passing from a power of the base to the base

Fix integers $k\ge 2$ and $r\ge 1$, and write $K=k^r$. A finite base-$K$ linear representation of a sequence over $\mathbb Z$ or $\mathbb Q$ can be converted effectively to a base-$k$ representation over the same ring, with the same value at every index. In particular a $K$-regular sequence over either ring is $k$-regular.

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)

## Proof depends on

- [Regular sequences have linear representations](has-klinear-representation-2.md)
- [Sequences with linear representations are regular over a Noetherian ring](is-kregular-sequence-over-2.md)

## Proof outline

Read base-$k$ digits least significant first. Buffer up to $r-1$ digits; completing a block of $r$ determines one base-$K$ digit and applies its matrix. The buffer has finitely many possible contents, so one copy of the old representation space per buffer suffices. The final column applies the matrix for an unfinished block, interpreted as one digit with zeros padded at its most significant end. An empty buffer needs no final matrix; in particular the empty expansion still gives the original value at zero.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4 and the proof of Theorem B, invoking Theorem 2.9 of J.-P. Allouche and J. Shallit, “The ring of $k$-regular sequences”, *Theoretical Computer Science* 98 (1992), 163–197.
