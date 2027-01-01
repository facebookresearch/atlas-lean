# Lenstra–Lenstra–Lovász theorem: deterministic polynomial-time factorization of rational polynomials

Every nonzero univariate polynomial with rational coefficients can be factored completely into a constant and irreducible factors in deterministic polynomial time (for integer coefficients, into its content and primitive irreducible factors; the content, an integer, is not factored) by reducing factor recombination to short-vector approximation via LLL lattice basis reduction.

**Theorem (Lenstra, Lenstra, and Lovász, 1982).** Let $f \in \mathbb{Z}[x]$ be a primitive polynomial of degree $d \ge 1$ with Euclidean coefficient norm $\|f\|_2$. Then the complete factorization of $f$ into irreducible polynomials in $\mathbb{Z}[x]$ (equivalently, in $\mathbb{Q}[x]$ by Gauss's lemma) can be computed deterministically in time

$$
O\!\left(d^{12} + d^9 (\log \|f\|_2)^3\right)
$$

bit operations (in particular, deterministic time polynomial in $d$ and the bit length of the coefficients of $f$).

## Depends on

None.

## Proof depends on

- [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md)
- [Berlekamp's theorem: deterministic polynomial-time factorization over finite fields of small characteristic](../../../FieldTheory/finite-fields/factoring-polynomials-over-finite-fields/berlekamp-polynomial-factorization.md)

## Expansion

Formalize the LLL polynomial-factorization reduction: (1) reduce $f$ to a primitive square-free polynomial in $\mathbb{Z}[x]$ via $\gcd(f, f')$; (2) for the current primitive square-free $f$, which is irreducible if its degree is $1$, find the smallest prime $p \nmid \mathrm{lc}(f)\,\mathrm{disc}(f)$, where $\mathrm{lc}(f)$ is the leading coefficient, so that reduction modulo $p$ keeps the degree and square-freeness ($2x + 1$ and $(2x + 1)(x + 1)$ have discriminant $1$, but lose degree modulo $2$; $p$ is bounded by $O(d \log(d \|f\|_2))$ via Chebyshev's prime bound) and compute the irreducible factorization of $f \bmod p$ deterministically via Berlekamp's algorithm ([Berlekamp's theorem: deterministic polynomial-time factorization over finite fields of small characteristic](../../../FieldTheory/finite-fields/factoring-polynomials-over-finite-fields/berlekamp-polynomial-factorization.md)); (3) Hensel-lift one irreducible factor $h \bmod p$ to a factor $h_k \bmod p^k$ for $p^k > 2^{2d^2} \|f\|_2^{2d}$; and (4) construct the integer lattice $L(h_k, m)$ of polynomials of degree $\le m$ divisible by $h_k$ modulo $p^k$, apply [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md) to obtain a short vector $b_1 \in L$ that must share a nontrivial $\gcd$ with $f$ in $\mathbb{Z}[x]$ whenever the true irreducible factor $h_0 \mid f$ divisible by $h_k \bmod p^k$ has degree $\le m$ (via Landau–Mignotte coefficient bounds and resultant non-vanishing), and iterate over $m$ to extract every irreducible factor.

## Sources

- A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, "Factoring polynomials with rational coefficients", *Mathematische Annalen* 261(4) (1982), 515–534.
