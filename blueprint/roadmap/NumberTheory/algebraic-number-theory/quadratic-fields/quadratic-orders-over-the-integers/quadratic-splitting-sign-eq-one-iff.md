# Sign $1$ means $p$ splits

Let $K$ be a number field with $[K : \mathbb{Q}] = 2$ and ring
of integers $\mathcal{O}_K$, and let $p$ be a prime number. Then
`NumberField.quadraticSplittingSign K p = 1` if and only if the prime factorization of
$p\mathcal{O}_K$ (`UniqueFactorizationMonoid.normalizedFactors`) is $\{\mathfrak{p},
\mathfrak{q}\}$ with $\mathfrak{p} \neq \mathfrak{q}$, i.e.
$p\mathcal{O}_K = \mathfrak{p}\mathfrak{q}$ with distinct primes.
