# Equality on a tail of the Church numerals

Let $Z$ be the tail-testing term with free variable $y$. For all closed terms $M,N$ and each $m\in\mathbb N$,
the following are equivalent:

- For **every closed term** $P$, one has $Z[P/y]\,\underline m\,M=_\omega Z[P/y]\,\underline m\,N$.
- For **every natural number** $k\ge m$, one has $M\,\underline k=_\omega N\,\underline k$.

Here substitution for $y$ avoids capture, and $\underline k$ is the Church numeral for $k$.

## Depends on

- [Equality in the sensible λ-theory Hω](closed-term-equality.md)
- [The λ-term that tests a tail of Church numerals](numeral-tail-term.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), Lemma 8.4, p. 14; convention for closed term variables, §2, p. 2.
