# Independence at a fixed word length

Let $A,B$ be unital von Neumann subalgebras of a tracial von Neumann algebra $(P,\tau)$. For an integer $k\ge 1$, the survey's **$k$-independence** predicate is

$$
I_k(A,B)\quad\Longleftrightarrow\quad
\tau(w)=0\quad\text{for every }w\in\mathcal W_k(A,B),
$$

where $\mathcal W_k(A,B)$ consists of the [centered alternating words](centered-alternating-words.md) of **exactly** length $k$. The test does not range over lengths up to $k$. At $k=1$ it asks only that centered letters have trace zero.

**Independence** without a length means $I_2(A,B)$. In terms of arbitrary, not necessarily centered, elements the plain-independence condition is

$$
\tau(ab)=\tau(a)\tau(b)\qquad(a\in A,\ b\in B).
$$

For [free independence](../../../../../Probability/high-dimensional-probability/free-probability/is-freely-independent.md), take the functional to be $\tau$ and the family to be $(A,B)$: the test runs over **every** positive length.

## Depends on

- [Tracial-ultraproduct conventions](tracial-ultraproduct-conventions.md)
- [Centered alternating words](centered-alternating-words.md)
- [Free independence](../../../../../Probability/high-dimensional-probability/free-probability/is-freely-independent.md)

## Proof depends on

None.

## Sources

- S. Kunnawalkam Elayavalli, [50 Open Problems: Ultraproduct II$_1$ factors](https://arxiv.org/abs/2511.20377v3), arXiv:2511.20377v3 (2026), p. 4, opening of “Lifting problems” (exact length and the meaning of plain independence). The comment after Problem 31 does not supply a different length convention here.
- S. Kunnawalkam Elayavalli and G. Patchell, *Sequential commutation in tracial von Neumann algebras*, Journal of Functional Analysis **288** (2025), 110719. Version read: [arXiv:2311.06392v4](https://arxiv.org/abs/2311.06392v4), §2.5, Definition 2.14 (independence and freeness of the centered parts).
- M. Ma, W. Wu and Y. Ye, [Orthogonal lifting and amenability in ultrapowers](https://arxiv.org/abs/2611.29924v1), preprint, arXiv:2611.29924v1 (2026), §1, p. 1, second paragraph, for the product-of-traces convention only. Their index $n$ tests lengths $1$ through $2n$, not just length $n$.
