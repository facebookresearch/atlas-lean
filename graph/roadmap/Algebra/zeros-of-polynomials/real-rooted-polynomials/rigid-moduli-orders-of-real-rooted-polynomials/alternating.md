# The coefficient signs forced by alternating root signs

Let $d\ge 2$ and let $Q(x)=\sum_{j=0}^d a_j x^j$ be a real polynomial with $a_d>0$ and
$a_j\ne 0$ for $0\le j\le d$. Suppose its $d$ roots $r_1,\ldots,r_d$, counted with
multiplicity, are real and ordered so that

$$
0<|r_1|<|r_2|<\cdots<|r_d|.
$$

Assume both signs occur and $r_i r_{i+1}<0$ for $1\le i<d$. Then the moduli order is **rigid**: every realization of this root-sign word has the same coefficient signs. In descending powers, the signs $s_k=\operatorname{sgn}(a_{d-k})$ for $0\le k\le d$ satisfy

$$
s_0=1,\qquad s_1=-\operatorname{sgn}(r_d),\qquad s_{k+2}=-s_k\quad(0\le k\le d-2).
$$

Equivalently, the coefficient sign word consists of the first $d+1$ entries of the pattern determined by the root of largest magnitude:

- For $r_d<0$, the pattern is $+,+,-,-,+,+,-,-,\ldots$.
- For $r_d>0$, the pattern is $+,-,-,+,+,-,-,+,\ldots$.

In even degree the alternating root-sign word begins and ends with opposite signs; in odd degree it begins and ends with the same sign. The mixed-sign case in degree two is included.

## Depends on

- [Reading coefficient signs and root signs in their respective orders](two-words.md)
- [When a mixed moduli order is rigid](rigidity.md)

## Proof depends on

- [Coefficient recurrence for multiplication by a linear polynomial](../../../polynomials/coefficients-of-products-with-linear-factors/get-d-mul-linear-coeff-list.md)
- [Coefficient-list multiplication agrees with polynomial multiplication](../../../polynomials/coefficients-of-products-with-linear-factors/of-coeff-list-mul-linear-coeff-list.md)
- [Coefficients of a product of affine linear polynomials](../../../polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)

## Sources

- Vladimir P. Kostov, *Hyperbolic polynomials and rigid orders of moduli*, Publ. Math. Debrecen 100 (2022), 119–128; preprint version [*Hyperbolic polynomials and rigid moduli orders*](https://arxiv.org/pdf/2008.11415v1), arXiv:2008.11415v1, §1, Notation 1 and Theorem 1(2), pp. 2–3, including its table by degree modulo four; §3, proof of part (2), pp. 5–6.
