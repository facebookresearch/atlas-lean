# Pairwise resultants of the Fibonacci and Lucas polynomials

In $\mathbb Q[x]$, let $F_0=0$, $F_1=1$ and let $L_0=2$, $L_1=x$. Both families follow the recurrence $P_{j+2}=xP_{j+1}+P_j$ for $j\ge0$. For positive integers $m,n$, put $d=\gcd(m,n)$ and let $\nu_2(k)$ denote the exponent of $2$ in a positive integer $k$. Use the signed Sylvester resultant with the actual degrees of its two arguments.

For two Fibonacci polynomials the indices determine whether the resultant is zero or one:

$$\operatorname{Res}(F_m,F_n)=\begin{cases}1&d=1,\\0&d>1.\end{cases}$$

For two Lucas polynomials one must compare the powers of two dividing the indices:

$$\operatorname{Res}(L_m,L_n)=\begin{cases}0&\nu_2(m)=\nu_2(n),\\2^d&\nu_2(m)\ne\nu_2(n).\end{cases}$$

For a Lucas polynomial of index $n$ and a Fibonacci polynomial of index $m$, in that order, the comparison is directional:

$$\operatorname{Res}(L_n,F_m)=\begin{cases}0&\nu_2(n)<\nu_2(m),\\2^{d-1}&\nu_2(n)\ge\nu_2(m).\end{cases}$$

## Depends on

- [Fibonacci and Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/README.md)
- [Generalized Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/generalized-fibonacci-polynomials/generalized-fibonacci-polynomial.md), specialized to recurrence coefficients $x,1$ and to the two initial pairs above.
- [The p-adic valuation of a product of nonzero integers is the sum of their p-adic valuations](../../NumberTheory/p-adic-numbers/p-adic-order-integer-additive.md), for the definition of $\nu_2$ at a positive index.

The resultant convention is the Sylvester determinant definition linked under Related results; no absolute value is taken.

## Proof depends on

- [Binet's formula for Fibonacci polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/fib-binet.md), for the difference of powers in the Fibonacci recurrence identities.
- [Binet's formula for Lucas polynomials](../../NumberTheory/linear-recurrences/fibonacci-polynomials/binet-formulas-for-fibonacci-and-lucas-polynomia/lucas-binet.md), for the sum of powers in the companion identities.

## Expansion

Supply the polynomial gcd tests in Proposition 12 and the resultant reductions in the proofs of Theorems 1–3. Specialize to the classical recurrence and its two initial pairs to obtain the three table entries, retaining the order of the arguments in the mixed case.

## Related results

- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md) is the definition used in all three statements.
- [When the resultant over a field vanishes](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/vanishing-resultant-and-coprimality.md) connects the polynomial gcd tests to the zero cases.

## Sources

- Rigoberto Flórez, Robinson A. Higuita and Alexander Ramírez, [*The Resultant, the Discriminant, and the Derivative of Generalized Fibonacci Polynomials*](https://cs.uwaterloo.ca/journals/JIS/VOL22/Florez/florez23.pdf), *Journal of Integer Sequences* **22** (2019), Article 19.4.4. Tables 1–3, printed p. 6, give the Fibonacci, Lucas, and Lucas–Fibonacci rows, respectively, from Theorems 1–3. Table 6, p. 9, gives the initial values and recurrences; the paper writes $D_n$ for $L_n$.
