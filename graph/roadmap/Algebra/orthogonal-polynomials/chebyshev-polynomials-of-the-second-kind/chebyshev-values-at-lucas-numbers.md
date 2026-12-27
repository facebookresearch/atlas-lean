# Chebyshev polynomials of the second kind at Lucas-number arguments

Let $U_n$ be the $n$-th Chebyshev polynomial of the second kind, with
$U_0(x)=1$, $U_1(x)=2x$ and $U_{k+2}(x)=2xU_{k+1}(x)-U_k(x)$ for
$x\in\mathbb C$ and integers $k\ge 0$. The Fibonacci and Lucas sequences
$(F_k)$ and $(L_k)$ both satisfy $a_{k+2}=a_{k+1}+a_k$ for integers $k\ge 0$,
with initial pairs $(0,1)$ and $(2,1)$, respectively.
For positive integers $r$, set $F_{-r}=(-1)^{r-1}F_r$ and $L_{-r}=(-1)^rL_r$.

Let $n$ be a positive integer and $p$ a nonzero integer. Then $F_p\ne 0$.
For even $p$,

$$
U_n\!\left(\frac{L_p}{2}\right)=\frac{F_{p(n+1)}}{F_p}.
$$

For odd $p$, with $i$ the imaginary unit ($i^2=-1$),

$$
U_n\!\left(\frac{iL_p}{2}\right)=i^n\frac{F_{p(n+1)}}{F_p}.
$$

## Depends on

- [Definition of the Chebyshev polynomials of the second kind](chebyshev-u.md)
- [Fibonacci numbers extended to negative indices](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/sury-s-identity-and-its-extensions/fib-at-int.md)
- [Lucas numbers at integer indices](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/sury-s-identity-and-its-extensions/lucas-at-int.md)

## Proof depends on

- [The zero of the integer-indexed Fibonacci sequence](fibonacci-zero.md)
- [Binet’s formula for natural indices](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/the-limit-of-successive-fibonacci-ratios/binet-s-formula-for-natural-indices.md)
- [Binet's formula for the Lucas numbers](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/cb-lucas-binet.md)
- [Product of the roots of $T^2-XT-1$](../../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/root-mul-other.md) at $X=1$
- [The square root of 5 is nonzero](../../../NumberTheory/linear-recurrences/fibonacci-lucas-numbers/binomial-sums-of-fibonacci-and-lucas-numbers/sqrt5-ne.md)
- [Evaluation of a second-kind Chebyshev polynomial at the mean of a reciprocal pair](chebyshev-u-reciprocal-pair.md)

## Sources

- [Kunle Adegoke, Robert Frontczak and Taras Goy, *Binomial Fibonacci Sums from Chebyshev Polynomials*, Journal of Integer Sequences 26 (2023), Article 23.9.6 (Lemma 27, first two identities, p. 15; conventions and equations (1) and (5), p. 2)][adegoke2023binomial].
- Mathlib, [`Int.fib_eq_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Fib/Basic.lean#L88 "Int.fib_eq_zero"), for the nonvanishing of the denominator.

[adegoke2023binomial]: https://cs.uwaterloo.ca/journals/JIS/VOL26/Goy/goy12.pdf
