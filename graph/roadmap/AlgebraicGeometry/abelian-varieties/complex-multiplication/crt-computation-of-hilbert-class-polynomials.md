# Chinese Remainder Theorem algorithm for Hilbert class polynomials

Using isogeny volcanoes to enumerate $\operatorname{Ell}_D(\mathbb{F}_p)$ across splitting primes $p$ whose product exceeds a coefficient height bound, the CRT algorithm computes $H_D(X) \in \mathbb{Z}[X]$ (or $H_D(X) \bmod M$) in quasi-linear time $\tilde{O}(|D|)$ under GRH.

Let $D < 0$ be a negative discriminant ($D \equiv 0, 1 \pmod{4}$) with class number $h = h(D)$, and let $B(D)$ be an explicit upper bound on $\max_k |c_k|$ where $H_D(X) = \sum_{k=0}^h c_k X^k \in \mathbb{Z}[X]$ (e.g., $\log B(D) = O(|D|^{1/2} \log^2 |D|)$).

Let $\mathcal{P}$ be a finite set of distinct primes $p$ satisfying $4p = t_p^2 - v_p^2 D$ with $p \nmid v_p$ (and $p > 3$) such that $\prod_{p \in \mathcal{P}} p > 2 B(D)$. For each $p \in \mathcal{P}$:

1. Locate one ordinary curve $E/\mathbb{F}_p$ with $\operatorname{End}(E) \cong \mathcal{O}_D$ by finding a curve of trace $\pm t_p$ and navigating the $\ell$-isogeny volcanoes for primes $\ell \mid v_p$.
2. Enumerate the full set $\operatorname{Ell}_D(\mathbb{F}_p)$ by acting with small prime ideals generating $\mathrm{Cl}(\mathcal{O}_D)$ via modular polynomials $\Phi_\ell(X, Y)$, and form $H_D(X) \bmod p = \prod_{j \in \operatorname{Ell}_D(\mathbb{F}_p)} (X - j) \in \mathbb{F}_p[X]$.
3. Reconstruct $H_D(X) \in \mathbb{Z}[X]$ (or explicitly $H_D(X) \bmod M$ for a target prime $M$ via explicit CRT without storing the giant integer coefficients) from $\{H_D(X) \bmod p\}_{p \in \mathcal{P}}$.

Under the Generalized Riemann Hypothesis, Sutherland's CRT algorithm computes $H_D(X)$ in expected time $O(|D| \log^{5 + o(1)} |D|)$ and space $O(|D|^{1/2} \log^3 |D|)$ (when outputting modulo $M$).

## Depends on

- [Integrality and ring-class-field generation of the Hilbert class polynomial](integrality-and-galois-action-of-hilbert-class-polynomial.md)
- [Isogeny volcano](../../elliptic-curves/isogeny-volcanoes/isogeny-volcano.md)

## Proof depends on

- [Integrality and ring-class-field generation of the Hilbert class polynomial](integrality-and-galois-action-of-hilbert-class-polynomial.md)
- [Isogeny volcano](../../elliptic-curves/isogeny-volcanoes/isogeny-volcano.md)

## Expansion

Break down into: (1) explicit logarithmic height bound for coefficients of $H_D(X)$ (Enge / Belding–Bröker–Enge–Lauter); (2) GRH density bounds for smooth splitting primes $4p = t^2 - v^2 D$ with small $v$; (3) correctness of volcano navigation and $\mathrm{Cl}(\mathcal{O}_D)$-orbit enumeration via $\Phi_\ell$; (4) explicit CRT reconstruction modulo $M$ with error-free rounding.

## Sources

- J. Belding, R. Bröker, A. Enge, and K. Lauter, "Computing Hilbert class polynomials", in *Algorithmic Number Theory (ANTS VIII)*, Lecture Notes in Computer Science 5011, Springer, 2008, pp. 282–295, [doi:10.1007/978-3-540-79456-1_19](https://doi.org/10.1007/978-3-540-79456-1_19).
- A. V. Sutherland, "Computing Hilbert class polynomials with the Chinese Remainder Theorem", *Mathematics of Computation* **80** (2011), 501–538, [doi:10.1090/S0025-5718-2010-02373-7](https://doi.org/10.1090/S0025-5718-2010-02373-7), Theorem 1.
