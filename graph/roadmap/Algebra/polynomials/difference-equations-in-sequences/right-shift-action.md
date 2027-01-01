# Rings of sequences indexed by a monoid

For a semiring $R$ and a monoid $M$, the semiring of $M$-sequences is the semiring of all maps from $M$ to $R$ under pointwise operations, on which $M$ acts by shifting the index.

Let $M$ be a monoid and $R$ a semiring. The semiring $R^M$ of *$M$-sequences* is the semiring of all maps $x \colon M \to R$, written $x = (x_\ell)_{\ell \in M}$, with pointwise addition and multiplication. The shifts form an action of $M$ on $R^M$ by [semiring endomorphisms](monoid-actions-on-rings.md): for $m \in M$, the shift $\sigma^m\bigl((x_\ell)_{\ell \in M}\bigr) = (x_{\ell m})_{\ell \in M}$ is a semiring endomorphism of $R^M$, and $m \mapsto \sigma^m$ is a monoid homomorphism from $M$ to the semiring endomorphisms of $R^M$ under composition, so $\sigma^1$ is the identity and $\sigma^{m_1} \sigma^{m_2} = \sigma^{m_1 m_2}$ for all $m_1, m_2 \in M$.

When $R$ is a [commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md), $R^M$ is the ring of $M$-sequences of the source's Example 2.8, a special case of the statement above.

## Remarks

The source's claims beyond the statement above. Its Example 2.2 ("Ring of sequences", indexed by $\mathbb{N}$ and $\mathbb{Z}$) and Example 2.7 ("Rings of sequences indexed by $\mathbb{N}^2$ and $\mathbb{Z}^2$"), p. 4, are stated for an additive index by [Right Shift Action of Add](right-shift-action-of-add.md). Its Example 2.9 ("Functions on words", over a finite alphabet), p. 5, is stated for any alphabet by [Right Shift Action of List](right-shift-action-of-list.md).

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, Section 2: Example 2.8 (p. 5) for the definition, and Examples 2.2 and 2.7 (p. 4) and 2.9 (p. 5) for the special cases.
