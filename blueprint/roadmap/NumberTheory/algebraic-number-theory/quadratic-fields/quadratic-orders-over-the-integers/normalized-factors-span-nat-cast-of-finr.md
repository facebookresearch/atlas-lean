# Decomposition of a rational prime in a quadratic field

Let $K$ be a number field with
$[K : \mathbb{Q}] = 2$, with ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`), and let
$p$ be a prime number. Then the prime factorization of $p\mathcal{O}_K$
(`UniqueFactorizationMonoid.normalizedFactors`, as a multiset) has exactly one of the shapes

* $\{\mathfrak{p}, \mathfrak{q}\}$ with $\mathfrak{p} \neq \mathfrak{q}$ and
  $N(\mathfrak{p}) = N(\mathfrak{q}) = p$ ($p$ splits);
* $\{\mathfrak{p}\}$ with $N(\mathfrak{p}) = p^2$ ($p$ is inert);
* $\{\mathfrak{p}, \mathfrak{p}\}$, i.e. $p\mathcal{O}_K = \mathfrak{p}^2$, with
  $N(\mathfrak{p}) = p$ ($p$ ramifies),

where $N$ is `Ideal.absNorm`. (The shapes are mutually exclusive, as multisets of different
cardinalities or numbers of distinct elements.)

This is the decomposition of $p$ in a quadratic field without the identification of the three
cases by the Kronecker symbol of the discriminant. The proof uses Mathlib's identity
$\sum_{\mathfrak{p} \mid p} e_{\mathfrak{p}} f_{\mathfrak{p}} =
\operatorname{rank}_{\mathbb{Z}}(\mathcal{O}_K) = 2$
(`Ideal.sum_ramification_inertia_eq_finrank`), with $e_{\mathfrak{p}}$ the multiplicity of
$\mathfrak{p}$ in $p\mathcal{O}_K$ and $N(\mathfrak{p}) = p^{f_{\mathfrak{p}}}$.
