# Ambainis: polynomial degree does not characterize quantum query complexity

Ambainis exhibited a total Boolean function whose exact polynomial degree is polynomially smaller than its bounded-error quantum query complexity, showing that the polynomial method does not always give tight quantum lower bounds.

**Theorem (Ambainis, 2006).** There is a family of total Boolean functions $f_d : \{0,1\}^{4^d} \to \{0,1\}$, obtained by iterating a fixed function on $4$ bits $d$ times, such that with $n = 4^d$,

$$
\deg(f_d) = 2^d = n^{1/2}, \qquad Q(f_d) = \Omega\bigl(n^{\log_4 2.5}\bigr) = \Omega\bigl(n^{0.66\ldots}\bigr),
$$

where $\deg$ is the degree of the unique multilinear polynomial representing $f_d$ and $Q$ is bounded-error quantum query complexity. Hence $Q(f) = \Omega(\deg(f)^{1.32\ldots})$ for these functions, so the polynomial-method lower bound $Q(f) \ge \widetilde{\deg}(f)/2$ is not tight in general, since $\widetilde{\deg}(f) \le \deg(f)$.

## Expansion

The base function $g$ on $4$ bits has degree $2$ but sensitivity-type properties that give it a large adversary bound; composition multiplies degrees exactly, so $\deg(g^{(d)}) = 2^d$. The quantum lower bound comes from the adversary method, whose value is multiplicative under composition for the weight schemes used, giving $\mathrm{Adv}(g^{(d)}) \ge \mathrm{Adv}(g)^d = 2.5^d$.

Key unstated prerequisites needed before this node is ready for formalization:

- The multilinear representation of Boolean functions and multiplicativity of degree under composition.
- The adversary lower bound and its behaviour under function composition.
- The specific base function on four bits with degree $2$ and adversary value $2.5$.

## Depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)
- [Ambainis adversary bound](ambainis-adversary-bound.md)

## Proof depends on

- [Polynomial method for quantum query complexity](polynomial-method-for-quantum-query-complexity.md)
- [Ambainis adversary bound](ambainis-adversary-bound.md)

## Sources

- A. Ambainis, “Polynomial degree vs. quantum query complexity”, *Journal of Computer and System Sciences* 72(2) (2006), 220–238, [doi:10.1016/j.jcss.2005.06.006](https://doi.org/10.1016/j.jcss.2005.06.006) (main theorem, stated in Section 1).
