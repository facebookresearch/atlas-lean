# Primes with prescribed genus characters of product one, represented by a form of discriminant $D$

**Primes with prescribed genus characters of product one, represented by a form of
discriminant $D$.** Let $D$ be a fundamental discriminant and let $p \mapsto s_p$ assign a sign
$\pm 1$ to each prime divisor $p$ of $D$, with $\prod_{p \mid D} s_p = 1$. Then there is a prime
$q$ coprime to $2D$ such that $\left(\frac{q}{p}\right) = s_p$ for each odd prime $p \mid D$,
`genusCharTwo D q` $= s_2$ when $D$ is even, and $D = b^2 - 4qc$ for some integers $b, c$, so
that $q$ is represented, primitively by $(1, 0)$, by the form $q x^2 + b x y + c y^2$ of
discriminant $D$. This combines `MetaMathlibExt.exists_prime_genusCharacters` and
`MetaMathlibExt.exists_discrim_eq_of_genusCharacters`.

## Sources

- Knapp, *Advanced Algebra* (digital second edition, 2016), Chapter I, Problems 38 and 39, p. 75.
