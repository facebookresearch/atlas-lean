# Hardness of SIS and LWE with small parameters

Micciancio and Peikert proved that the short integer solution problem stays as hard as worst-case lattice problems even when the modulus is only slightly larger than the norm bound, and that LWE with small errors is hard with few samples.

**Theorem (Micciancio–Peikert, 2013).** Let $n$ be the dimension, $m = \mathrm{poly}(n)$, $\beta \ge 1$ a norm bound and $q$ a modulus. (a) For every constant $\delta > 0$ and every $q \ge \beta \cdot n^{\delta}$, solving the short integer solution problem $\mathrm{SIS}_{n,q,\beta,m}$ (finding nonzero $z \in \mathbb{Z}^m$ with $Az \equiv 0 \pmod q$ and $\lVert z \rVert \le \beta$ for uniform $A \in \mathbb{Z}_q^{n \times m}$) with non-negligible probability is at least as hard as approximating the shortest independent vectors problem $\mathrm{SIVP}_{\gamma}$ in the worst case within $\gamma = \beta \cdot \tilde O(\sqrt{n})$, with analogous statements for the $\ell_\infty$ norm. (b) Learning with errors with binary (or other small) errors remains as hard as standard LWE in dimension $\Theta(n / \log n)$ when the number of samples is $n(1 + \Omega(1/\log n))$.

## Expansion

The reduction for (a) improves the Micciancio–Regev combining step: given SIS solutions for many independently generated instances built from discrete Gaussian lattice samples, it combines them into a short lattice vector, but uses a new analysis of sums of discrete Gaussians over cosets with arbitrary (not necessarily large) moduli so that $q$ need only exceed $\beta$ by a small polynomial factor. For (b), LWE with small errors is related to LWE in a smaller dimension via the hardness of a related SIS-type problem and a dimension-modulus switch.

Key unstated prerequisites needed before this node is ready for formalization:

- The short integer solution problem and its worst-case to average-case reduction.
- Discrete Gaussians, smoothing parameters and sums of discrete Gaussians.
- The learning-with-errors problem.

## Depends on

- [The short integer solution problem (SIS)](../../lattice-and-code-based-cryptography/lattice-problems/short-integer-solution-problem.md)

## Proof depends on

- [Ajtai–Micciancio–Regev worst-case to average-case reduction for SIS](ajtai-micciancio-regev-sis-reduction.md)
- [The short integer solution problem (SIS)](../../lattice-and-code-based-cryptography/lattice-problems/short-integer-solution-problem.md)

## Sources

- D. Micciancio and C. Peikert, "Hardness of SIS and LWE with Small Parameters", Advances in Cryptology – CRYPTO 2013, LNCS 8042, 21–39, [https://doi.org/10.1007/978-3-642-40041-4_2](https://doi.org/10.1007/978-3-642-40041-4_2) (main theorems on SIS with small modulus and LWE with small errors).
