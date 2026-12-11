# Encoding a Diophantine solution as a zero term

Fix integers $k\ge 2$ and $t\ge 1$. Given $p\in\mathbb Z[X_1,\ldots,X_t]$, choose an integer $r\ge 1$ with $K=k^r>t$. For $m\in\mathbb N_0$, let $z=(m)_K$ be its standard expansion (empty at zero), and let $|z|_d$ count the occurrences of digit $d$. Put

$$
h_p(m)=p\bigl(|z|_1,\ldots,|z|_t\bigr).
$$

One can construct an integer linear representation in base $k$ for $h_p$. It has a zero term if and only if $p$ has a zero in $\mathbb N_0^t$.

## Depends on

- [$k$-regular integer sequences](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Digit counts in a canonical expansion](../../../../../NumberTheory/digits-numeration/digit-properties/irwin-series/digit-count.md)

## Proof depends on

- [Polynomials in digit counts are regular sequences](../digit-count-polynomials.md)
- [Passing from a power of the base to the base](../power-base-descent.md)

## Remarks

Krenn and Shallit's proof (§4.1, Theorem H), paraphrased: Remark 1.1 gives effective regularity over $\mathbb Z$ for a polynomial in base-$K$ digit counts; Allouche and Shallit [1, Theorem 2.9] give the passage from $K=k^r$ to $k$. To prescribe the first $t$ counts, the proof uses the word $1^{x_1}\cdots t^{x_t}$, where exponents denote repetition. Theorem J (§4.2) uses the unsquared polynomial itself in one residue class.

The [digit-count gap construction](../diophantine-digit-count-gap.md) uses a different sequence: an extra digit lets each solution produce infinitely many zero terms.

## Expansion

The two directions (derived, not stated in the source): every digit-count tuple is nonnegative, so a zero term supplies a nonnegative integer root. Conversely, all digits used in the word for a root are nonzero, so a nonempty word is already a canonical expansion. For the all-zero tuple the word is empty and represents $m=0$.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences,” *Theoretical Computer Science* 907 (2022), 34–44, [doi:10.1016/j.tcs.2022.01.018](https://doi.org/10.1016/j.tcs.2022.01.018); [arXiv:2005.09507v2](https://arxiv.org/abs/2005.09507v2), §1.2, Remark 1.1, §4.1, proof of Theorem H, and §4.2, proof of Theorem J.
