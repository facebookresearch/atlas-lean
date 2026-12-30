# Edges of the event graph

Let $G$ be a finite chemical reaction network on a finite species set $S$. Write $x^a=\prod_{s\in S}x_s^{a_s}$ for the monic monomial with exponent vector $a\in\mathbb N^S$.

The **event graph** of $G$ has all monic monomials as vertices, including $1$. Its directed edges are exactly

$$
W x^a \longrightarrow W x^b
$$

for a reaction $a\to b$ of $G$ and an arbitrary monic monomial $W$. The same factor $W$ occurs at both endpoints.

## Depends on

- [Chemical reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Directed reaction relation on complexes](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reacts.md)
- [Monomial of a complex](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/mono.md)

## Proof depends on

## Sources

- Manoj Gopalkrishnan, *Catalysis in Reaction Networks*, [arXiv:1006.3627v3](https://arxiv.org/abs/1006.3627v3) (2011), Definition 3.1, p. 7.
- Journal edition: *Bulletin of Mathematical Biology* 73 (2011), 2962–2982 (not read; unverified).
