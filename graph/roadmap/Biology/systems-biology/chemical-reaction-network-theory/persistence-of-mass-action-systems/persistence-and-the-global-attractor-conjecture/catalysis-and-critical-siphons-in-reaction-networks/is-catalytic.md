# Catalytic reaction network

Let $G$ be a finite chemical reaction network on a finite species set. A monomial $M$ reaches a monomial $N$ if there is a finite directed path, possibly of length zero, from $M$ to $N$ in the event graph of $G$.

The network is **catalytic** if there exist monic monomials $M,N$ such that $M$ reaches $N$ but $M/d$ does not reach $N/d$, where $d=\gcd(M,N)$. The exponent of each species in $d$ is the minimum of its exponents in $M$ and $N$.

## Remarks

The source's claims beyond the statement above.

In Gopalkrishnan's catalytic network of two reversible reactions, the forward steps $x+y\to p$ and $p+q\to x+z$ regenerate the catalyst $x$ (Examples 3.2 and 3.5, pp. 6 and 8).

Gopalkrishnan's synthetic DNA strand-displacement amplifier, the seesaw gate with the same species as input and output, is catalytic and has a [critical siphon](is-critical-siphon.md) (Example 4.2, pp. 10–11, and the paragraph after Definition 6.2, p. 17).

## Depends on

- [Edges of the event graph](event-edge.md)

## Proof depends on

## Sources

- Manoj Gopalkrishnan, *Catalysis in Reaction Networks*, [arXiv:1006.3627v3](https://arxiv.org/abs/1006.3627v3) (2011), Definition 3.2, p. 8.
- Journal edition: *Bulletin of Mathematical Biology* 73 (2011), 2962–2982 (not read; unverified).
