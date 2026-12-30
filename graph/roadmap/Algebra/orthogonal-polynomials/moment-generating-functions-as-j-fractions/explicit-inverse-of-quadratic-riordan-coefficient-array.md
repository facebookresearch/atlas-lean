# Explicit inverse of a quadratic Riordan coefficient array

**Lemma.** Let $a,b,c,d$ be real numbers with $b\ne0$ and $b-d\ne0$. Put $D(t)=1+at+bt^2$ and $N(t)=1+ct+dt^2$. Let $R$ be the [ordinary Riordan coefficient array](../riordan-coeff-orth-equiv.md) with pair $(N(t)/D(t),t/D(t))$. Here a pair $(g(t),f(t))$ denotes the array with entry $[t^n]g(t)f(t)^k$ in row $n$ and column $k$, for $n,k\ge0$, where $[t^n]$ extracts the coefficient of $t^n$.

Take the square root with constant term $1$ in the real formal power series ring, and put

$$
U(t)=\frac{1-at-\sqrt{1-2at+(a^2-4b)t^2}}{2bt}.
$$

The inverse array $R^{-1}$ has Riordan pair

$$
\left(\frac{D(U(t))}{N(U(t))},\ U(t)\right).
$$

## Depends on

- [Meixner-type characterization of Riordan orthogonal polynomial arrays](../riordan-coeff-orth-equiv.md), for the coefficient-array convention.

## Proof depends on

None.

## Sources

- Paul Barry and Arnauld Mesinga Mwafise, [*Classical and Semi-Classical Orthogonal Polynomials Defined by Riordan Arrays, and Their Moment Sequences*](https://cs.uwaterloo.ca/journals/JIS/VOL21/Barry/barry362.pdf), *Journal of Integer Sequences* **21** (2018), Article 18.1.5, §2, pp. 4–5, and §4, p. 6. The inverse-pair rule on p. 5 gives the first component in substitution form; the display for $M=R^{-1}$ on p. 6 gives the explicit second component.
