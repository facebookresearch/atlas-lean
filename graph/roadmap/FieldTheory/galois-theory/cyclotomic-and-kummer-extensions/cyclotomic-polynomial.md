# Cyclotomic polynomial

A *primitive $n$-th root of unity* in a field $F$, for an integer $n \ge 1$, is an element of $F^\times$ whose
multiplicative order is exactly $n$: an element $\zeta$ with $\zeta^n = 1$ and $\zeta^j \ne 1$ for $1 \le j < n$.

For an integer $n \ge 1$, the *$n$-th cyclotomic polynomial* is the polynomial

$$\Phi_n(X) = \prod_{\substack{1 \le k \le n \\ \gcd(k, n) = 1}} \bigl(X - e^{2\pi i k/n}\bigr) \in \mathbb{C}[X],$$

the product of the factors $X - \zeta$ as $\zeta$ runs over the primitive $n$-th roots of unity in $\mathbb{C}$, each
taken once. For example $\Phi_1 = X - 1$, $\Phi_2 = X + 1$, $\Phi_3 = X^2 + X + 1$ and $\Phi_4 = X^2 + 1$.

Milne introduces $\Phi_n$ as what remains of $X^n - 1$ once the factors $X - \zeta$ with $\zeta$ a root of some
$X^d - 1$, $d$ a divisor of $n$ with $d < n$, are removed, which is the product above.

## Depends on

- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), for the order of $\zeta$ in $F^\times$
- [Field](../../../Algebra/rings-and-fields/field.md)

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 64 (a primitive $n$-th root of $1$ in $F$ is an element of order
  $n$ in $F^\times$) and p. 65 (the definition of $\Phi_n$ and its expression as the product over the primitive
  $n$-th roots of $1$; the examples $\Phi_1, \Phi_2, \Phi_3$).
- Keith Conrad, *Cyclotomic extensions*, expository notes,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, §1, p. 2 (primitive $n$-th roots of unity)
  and §5, p. 9 (the explicit product over $e^{2\pi i k/n}$ with $(k, n) = 1$, and the table of $\Phi_1, \dots, \Phi_{10}$).
