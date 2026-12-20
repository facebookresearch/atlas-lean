# Provably weak instances of Poly-LWE and Ring-LWE via ring homomorphisms

When $f(x) \in \mathbb{Z}[x]$ has a root $\alpha \in \mathbb{F}_q$ of small multiplicative order (such as $\alpha = 1$) and the error polynomial evaluates under $x \mapsto \alpha$ to a non-uniform subset of $\mathbb{F}_q$, Decision-PLWE and non-dual Ring-LWE are broken in time $O(q \cdot \operatorname{poly}(n, \log q))$ using ring-homomorphism distinguishers.

Let $f(x) \in \mathbb{Z}[x]$ be a monic irreducible polynomial of degree $n$, let $q$ be a prime modulus, and suppose $f(\alpha) \equiv 0 \pmod{q}$ for an element $\alpha \in \mathbb{F}_q$ of small multiplicative order $r = \operatorname{ord}_{\mathbb{F}_q^\times}(\alpha)$ (most simply $\alpha = 1$ with $r = 1$, or $\alpha = \pm 1$ with $r \le 2$). Evaluation at $\alpha$ defines a surjective ring homomorphism

$$
\varphi_\alpha : R_q = \mathbb{Z}_q[x]/(f(x)) \longrightarrow \mathbb{F}_q, \qquad g(x) \longmapsto g(\alpha) \bmod q.
$$

Suppose the PLWE error $e(x) = \sum_{j=0}^{n-1} e_j x^j$ has Gaussian width $\sigma > 0$ small enough that $e(\alpha) \bmod q$ is concentrated on a proper subset $S \subsetneq \mathbb{F}_q$ with high probability (for instance, when $\alpha = 1$ and $\sqrt{n}\,\sigma \ll q$, the sum $\sum_{j=0}^{n-1} e_j$ lies in $[-c\sqrt{n}\sigma, c\sqrt{n}\sigma] \bmod q$).

1. **EHL Decision-PLWE attack:** Testing each candidate guess $g \in \mathbb{F}_q$ for $\varphi_\alpha(s)$ by checking whether $b(\alpha) - g \cdot a(\alpha) \bmod q \in S$ across $m = O(\log q)$ samples distinguishes Decision-PLWE from uniform (and recovers $\varphi_\alpha(s) \in \mathbb{F}_q$) in time $O(q \cdot \operatorname{poly}(n, \log q))$ with overwhelming probability.
2. **Provably weak Ring-LWE families (Elias–Lauter–Ozman–Stange):** For explicit infinite families of monogenic number fields $K = \mathbb{Q}[x]/(f(x))$ with bounded canonical-to-coefficient distortion and $f(1) \equiv 0 \pmod{q}$ (including families of degree $n = 2^k$ with $f(x) = x^n + q - 1$), transferring the EHL homomorphism attack from PLWE to Ring-LWE yields provably weak instances of Decision-Ring-LWE with Gaussian error width $\sigma = \Theta(\sqrt{n} / q^{1 - \varepsilon})$.

## Depends on

- [Polynomial Learning With Errors (Poly-LWE)](polynomial-learning-with-errors.md)
- [Canonical-to-coefficient embedding distortion between Ring-LWE and Poly-LWE](canonical-to-coefficient-embedding-distortion.md)

## Proof depends on

- [Polynomial Learning With Errors (Poly-LWE)](polynomial-learning-with-errors.md)
- [Canonical-to-coefficient embedding distortion between Ring-LWE and Poly-LWE](canonical-to-coefficient-embedding-distortion.md)

## Expansion

Break down into: (1) kernel and surjectivity of $\varphi_\alpha : \mathbb{Z}_q[x]/(f) \to \mathbb{F}_q$; (2) tail bound on $|e(\alpha)|$ when $\alpha = \pm 1$ and $e_j$ are independent Gaussians of width $\sigma$; (3) false-positive bound for wrong guesses $g \neq \varphi_\alpha(s)$ over $m$ independent samples; (4) distortion bound transferring the weak PLWE family $f(x) = x^n + q - 1$ to non-dual Ring-LWE.

## Sources

- K. Eisenträger, S. Hallgren, and K. Lauter, "Weak instances of PLWE", in *SAC 2014*, Lecture Notes in Computer Science 8781, Springer, 2014, pp. 183–194, [doi:10.1007/978-3-319-13051-4_11](https://doi.org/10.1007/978-3-319-13051-4_11), Theorem 1.
- Y. Elias, K. E. Lauter, E. Ozman, and K. E. Stange, "Provably weak instances of Ring-LWE", in *CRYPTO 2015*, Lecture Notes in Computer Science 9215, Springer, 2015, pp. 63–92, [doi:10.1007/978-3-662-47989-6_4](https://doi.org/10.1007/978-3-662-47989-6_4), Theorem 1 and Theorem 2.
