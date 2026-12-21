# Chebyshev polynomials of the second kind at Lucas-number arguments

Let $U_n$ be the Chebyshev polynomial of the second kind, normalized by $U_0(x)=1$, $U_1(x)=2x$ and $U_{n+2}(x)=2xU_{n+1}(x)-U_n(x)$. Write $F_p$ and $L_p$ for the Fibonacci and Lucas numbers. Both sequences satisfy $a_{p+2}=a_{p+1}+a_p$, with initial pairs $(0,1)$ and $(2,1)$, respectively. Negative indices are allowed: for $r\ge 1$, $F_{-r}=(-1)^{r-1}F_r$ and $L_{-r}=(-1)^r L_r$.

Fix a positive integer $n$. If $p$ is a nonzero even integer, then

$$
U_n\!\left(\frac{L_p}{2}\right)=\frac{F_{p(n+1)}}{F_p}.
$$

If $p$ is an odd integer, the argument and the value acquire different factors of the imaginary unit $i$ ($i^2=-1$):

$$
U_n\!\left(\frac{i L_p}{2}\right)=i^n\frac{F_{p(n+1)}}{F_p}.
$$

## Depends on

- [Coefficients of the Chebyshev polynomials of the second kind](chebyshev-u-coeff-eq-binomial-sum.md), for the ordinary family $U_n$ rather than a modified Chebyshev family.
- [Fibonacci numbers extended to negative indices](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/sury-s-identity-and-its-extensions/fib-at-int.md)
- [Lucas numbers at integer indices](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/sury-s-identity-and-its-extensions/lucas-at-int.md)

## Proof depends on

- [Binet formula for generalized Fibonacci sequences](../../../NumberTheory/linear-recurrences/second-order-sequences/horadam-and-generalized-fibonacci-sequences/generalized-fibonacci-binet.md), with recurrence coefficient $1$ and initial pair $(0,1)$, for $F_r$ at nonnegative indices.
- [Binet's formula for the Lucas numbers](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/cb-lucas-binet.md), for the sum of the powers of the same two roots at nonnegative indices.
- [Product of the roots of $T^2 - XT - 1$](../../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/root-mul-other.md), specialized at $X=1$: the Fibonacci Binet roots have product $-1$, so their $p$th powers have product $(-1)^p$.
- [Binet formula for second-order linear recurrences](../../../NumberTheory/linear-recurrences/recurrence-theory/binet-closed-form-second-order.md), applied to $U_n(z)$ with characteristic polynomial $t^2-2zt+1$.

## Expansion

Specialize the Binet expressions in equations (1) and (5) of Adegoke–Frontczak–Goy (p. 2) to the two Lucas-number arguments in Lemma 27. Track the factor $i^n$ in the odd case and justify division by $F_p$ for signed nonzero $p$.

## Sources

- Kunle Adegoke, Robert Frontczak and Taras Goy, [*Binomial Fibonacci Sums from Chebyshev Polynomials*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Goy/goy12.pdf), *Journal of Integer Sequences* **26** (2023), Article 23.9.6. The two evaluations are the first two identities of Lemma 27, p. 15; the sequence conventions and the normalization of $U_n$ are on p. 2.
