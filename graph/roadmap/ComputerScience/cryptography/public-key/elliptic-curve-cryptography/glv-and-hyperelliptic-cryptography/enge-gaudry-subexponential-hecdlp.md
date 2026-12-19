# Enge–Gaudry subexponential index calculus for high-genus hyperelliptic curves

When the genus $g$ of a hyperelliptic curve $C/\mathbb{F}_q$ grows with $\log q$ so that $g / \log q \to \infty$, the Enge–Gaudry index-calculus algorithm solves HECDLP in proven expected subexponential time $L_{q^g}(1/2, \sqrt{2} + o(1))$.

Let $L_N(\alpha, c) = \exp\bigl((c + o(1)) (\log N)^\alpha (\log \log N)^{1 - \alpha}\bigr)$ denote the subexponential complexity function for $N = q^g$. Consider a family of imaginary hyperelliptic curves $C/\mathbb{F}_q$ of genus $g$ with group order $N \approx q^g$ satisfying the high-genus regime $g / \log q \to \infty$ (as $q^g \to \infty$).

Using a smoothness bound $B = \lfloor \frac{1}{2\sqrt{2}} \sqrt{g \log_q g} \rfloor$ (in degree of irreducible polynomials over $\mathbb{F}_q$) to form the factor base of all prime divisors of degree at most $B$, the **Enge–Gaudry index-calculus algorithm** solves the HECDLP in $\mathrm{Jac}(C)(\mathbb{F}_q)$ in **unconditionally proven** probabilistic expected time

$$
L_{q^g}\!\left(\tfrac{1}{2}, \sqrt{2}\right) = \exp\!\left((\sqrt{2} + o(1))\sqrt{\log(q^g)\,\log\log(q^g)}\right)
$$

(and in $L_{q^g}(1/2, c)$ with an explicit constant depending on $r = g/\log q$ when $g/\log q$ is bounded away from zero). This makes high-genus hyperelliptic curves asymptotically no harder than factoring or finite-field discrete logarithms of comparable group size.

## Depends on

- [Hyperelliptic curve discrete logarithm problem (HECDLP)](hyperelliptic-curve-discrete-logarithm-problem.md)
- [Gaudry–Thériault index calculus on fixed-genus hyperelliptic curves](gaudry-index-calculus-on-hyperelliptic-curves.md)

## Proof depends on

- [Hyperelliptic curve discrete logarithm problem (HECDLP)](hyperelliptic-curve-discrete-logarithm-problem.md)

## Expansion

Break down into: (1) smooth divisor counting in $\mathrm{Jac}(C)(\mathbb{F}_q)$ via generating series of effective divisors of degree $\le g$ factored into prime divisors of degree $\le B$; (2) rigorous lower bound on the density of $B$-smooth reduced divisors (avoiding heuristics needed for integer factoring); (3) balancing relation collection against sparse linear algebra over $\mathbb{Z}/n\mathbb{Z}$ to minimize the exponent at $\sqrt{2}$.

## Sources

- A. Enge and P. Gaudry, "A general framework for subexponential discrete logarithm algorithms", *Acta Arithmetica* **102** (2002), 83–103, [doi:10.4064/aa102-1-6](https://doi.org/10.4064/aa102-1-6), Theorem 5.
- L. M. Adleman, J. DeMarrais, and M.-D. Huang, "A subexponential algorithm for discrete logarithms over the rational subgroup of the Jacobians of large genus hyperelliptic curves over finite fields", in *ANTS I*, LNCS 877, Springer, 1994, pp. 28–40, [doi:10.1007/3-540-58691-1_39](https://doi.org/10.1007/3-540-58691-1_39).
