# Evaluation of a second-kind Chebyshev polynomial at the mean of a reciprocal pair

Let $u,v$ be distinct complex numbers with $uv=1$. Let $U_n$ be the
Chebyshev polynomial of the second kind, with $U_0(x)=1$, $U_1(x)=2x$ and
$U_{k+2}(x)=2xU_{k+1}(x)-U_k(x)$ for every integer $k\ge 0$.
For every integer $n\ge 0$,

$$
U_n\!\left(\frac{u+v}{2}\right)=\frac{u^{n+1}-v^{n+1}}{u-v}.
$$

## Depends on

- [Definition of the Chebyshev polynomials of the second kind](chebyshev-u.md)

## Proof depends on

- [Binet identity for a second-order recurrence with reciprocal roots](../../not-yet-classified/sub-mul-eq-pow-succ-sub-pow-succ-of-recu.md)

## Sources

- [Kunle Adegoke, Robert Frontczak and Taras Goy, *Binomial Fibonacci Sums from Chebyshev Polynomials*, Journal of Integer Sequences 26 (2023), Article 23.9.6 (p. 2, definition of $U_n$ and equation (5))][adegoke2023binomial]. Here $u,v$ denote the roots $x\pm\sqrt{x^2-1}$ in (5), with $x=(u+v)/2$.

[adegoke2023binomial]: https://cs.uwaterloo.ca/journals/JIS/VOL26/Goy/goy12.pdf
