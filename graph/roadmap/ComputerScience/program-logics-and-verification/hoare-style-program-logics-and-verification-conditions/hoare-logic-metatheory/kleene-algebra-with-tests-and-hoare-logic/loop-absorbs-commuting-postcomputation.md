# A loop absorbs a commuting postcomputation

Let $b$ be a test and $p,q$ arbitrary elements of a Kleene algebra with tests. Write $\bar b$ for the complement of $b$. If $bq=qb$, then

$$
(bp)^*\bar bq=\bar bq+b\bigl(bp(\bar bq+b)\bigr)^*\bar b.
$$

The left-hand side runs the loop on $b$ with body $p$, then runs $q$. The right-hand side runs $q$ directly if $b$ is initially false. Otherwise it runs a loop on $b$ whose body first executes $p$ and then runs $q$ if $b$ has become false, or skips if $b$ is still true. Commutation ensures that running $q$ when $b$ is false does not make $b$ true again. When $p$ and $q$ are while-free, the result is a conditional with at most one loop.

## Proof

Set $A=\bar bq+b$. Commutation with $\bar b$ follows from commutation with $b$. Consequently $Ab=b$ and $A\bar b=\bar bq$. Unfolding the star in the loop branch kills the zero-iteration term because $b\bar b=0$. Sliding then gives

$$
b(bpA)^*\bar b=bpA(bpA)^*\bar b=bp(Abp)^*A\bar b=bp(bp)^*\bar bq.
$$

Unfolding the star on the original side gives $(bp)^*\bar bq=\bar bq+bp(bp)^*\bar bq$, the same sum as on the rewritten side.

## Depends on

- [Kleene algebras with tests](kleene-algebras-with-tests.md)

## Proof depends on

- [Commuting with a test and its complement](commuting-with-a-test-and-its-complement.md)

## Sources

- D. Kozen, "Kleene algebra with tests", *ACM Transactions on Programming Languages and Systems* 19(3):427–443, 1997, author copy <https://www.cs.cornell.edu/~kozen/Papers/kat.pdf>, §3.5, equations (39) and (42)–(44) and the calculation immediately following (author-copy pp. 12–13); §2, equations (12) and (19).
