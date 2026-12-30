# Size of a complete linear system over a finite field

Let $F$ be the function field of a
curve over a finite field $K$ with $q$ elements (`IsCurveOver K F`), with field of constants $K$
(`ConstantsAreBase K F`). For a divisor $C$, let $\ell(C)$ be the dimension over $K$ of the space
$L(C)$ of the $f \in F$ that are $0$ or have order at least $-C(v)$ at every place $v$. Then the
number $N$ of effective divisors linearly equivalent to $C$ (`LinSys C`) satisfies
$(q - 1) N + 1 = q^{\ell(C)}$.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Lemma 5.1.4.
