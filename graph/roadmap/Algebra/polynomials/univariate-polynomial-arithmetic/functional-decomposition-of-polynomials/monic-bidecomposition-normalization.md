# Monic normalization of a two-factor polynomial decomposition

**Lemma (Giesbrecht, §1.1, p. 12).** Let $K$ be a field and let $f,g,h\in K[X]$ satisfy $f=g\circ h$, where $f$ is monic and $g$ and $h$ have degree greater than one. Write $c$ for the leading coefficient of $h$ and $b=h(0)$. Then

$$f=g_0\circ h_0,\qquad g_0(X)=g(cX+b),\qquad h_0(X)=\frac{h(X)-b}{c}.$$

Both $g_0$ and $h_0$ are monic, and $h_0(0)=0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](composition.md)

## Sources

- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), arXiv:1004.5433v1, §1.1, p. 12, displayed normalization formula for $f=g\circ h$, specialized to monic $f$.
