# The gcd of a geometric sum and its ratio minus one

Let $q$ be an integer and let $n\ge1$. Then

$$
\gcd(1+q+\cdots+q^{n-1},\ q-1)=\gcd(n,\ q-1).
$$

Here $\gcd(m,0)=|m|$, and $q$ can be negative. For $q=1$ the sum is $n$, and both sides are $\gcd(n,0)=n$. In particular the two numbers on the left are coprime if $q-1$ divides $n-1$, for example if $q\ge1$ and $n=q$.

For $q\ne1$ the sum is $(q^n-1)/(q-1)$.

## Depends on

None.

## Proof depends on

- $(1+q+\cdots+q^{i-1})(q-1)=q^i-1$ in a ring (`geom_sum_mul` in Mathlib), for the closed form and for the divisibility of $q^i-1$ by $q-1$
- Adding a multiple of the second number to the first one does not change the gcd of two integers (`Int.gcd_add_mul_right_left` in Mathlib)

## Expansion

The proof writes the sum as $n$ plus a multiple of $q-1$. No further steps need pages.

## Sources

The statement is elementary, and its proof is given in the description of this change.
