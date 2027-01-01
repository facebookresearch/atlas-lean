# Four cutoff weights for a difference of consecutive coefficients

Let $2<p<q<r$ be primes and $k\ge 1$ an integer. For $d=pq$ or $pqr$, put $a_d(j)=[X^j]\Phi_d(X)$, zero above the degree. For $h\in\{k-1,k\}$ let $f_h(m)$ be the least nonnegative residue of $r^{-1}(h-m)$ modulo $pq$ and put $b_h(i)=a_{pq}(i)$ if $ri\le h$, zero otherwise, for $0\le i<pq$.

Then the difference is

$$
\begin{aligned}
a_{pqr}(k)-a_{pqr}(k-1)
&= b_k(f_k(0))-b_k(f_k(q))\\
&\quad -b_{k-1}(f_{k-1}(p-1))+b_{k-1}(f_{k-1}(p-1+q)).
\end{aligned}
$$

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Residues and cutoff weights in Kaplan's formula](kaplan-cutoff.md)
- [Polynomial coefficients](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree and integrality of the cyclotomic polynomial](../../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/cyclotomic-and-kummer-extensions/cyclotomic-polynomial-monic-integer-coefficients.md)

## Proof depends on

- [Kaplan's formula for a ternary cyclotomic coefficient](kaplan-coefficient-formula.md)

## Sources

- Y. Gallot and P. Moree, [*Neighboring ternary cyclotomic coefficients differ by at most one*](https://arxiv.org/pdf/0810.5496v1), *Journal of the Ramanujan Mathematical Society* **24** (2009), 235–248. Locations in arXiv:0810.5496v1: §4, equations (6)–(8), p. 7.
