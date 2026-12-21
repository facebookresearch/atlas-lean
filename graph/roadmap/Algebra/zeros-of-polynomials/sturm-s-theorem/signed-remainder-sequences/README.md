# Signed remainder sequences

Let $K$ be a field with decidable equality. For $p,q\in K[X]$, define the list $S(p,q)$ as follows:

- If $p=0$, the list is empty, regardless of $q$.
- If $p\ne0$ and $q=0$, the list consists only of $p$.
- If $p$ and $q$ are both nonzero, start with $p$ and continue with $S(q,-\operatorname{rem}(p,q))$, where $\operatorname{rem}(p,q)$ is the remainder on dividing $p$ by $q$.

There is no degree-order hypothesis on the starting pair. The second input is a polynomial in its own right, not necessarily the derivative of the first.

## Idea

Each new entry is the negative remainder from the preceding pair. This two-input construction does not require either input to be the derivative of the other.

## Statements

- [The signed remainder sequence of two polynomials](two-input-signed-remainders.md)
- [A signed remainder sequence contains no zero polynomial](zero-is-not-an-entry.md) — distinguishes termination from appending a zero remainder.
- [Common divisors divide every signed remainder](common-divisors.md) — explains why a divisor of both inputs persists along the sequence.
- [A common polynomial multiplier scales the entire signed remainder sequence](common-polynomial-multiplier.md) — compares the whole sequence after simultaneous scaling.
