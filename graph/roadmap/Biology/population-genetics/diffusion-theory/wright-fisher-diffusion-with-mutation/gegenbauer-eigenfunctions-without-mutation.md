# Gegenbauer eigenfunctions of the neutral generator without mutation

Let $L_0 = L_{0,0}$ be the [Wright–Fisher generator with two-way mutation](mutation-generator.md) with $\theta_1 = \theta_2 = 0$, so that $L_0f = \frac12x(1 - x)f''$, and let $C_m^{(3/2)}$, $m \ge 0$, be the Gegenbauer polynomials of index $3/2$: $C_0^{(3/2)} = 1$, $C_1^{(3/2)}(z) = 3z$ and $(m + 2)C_{m+2}^{(3/2)}(z) = (2m + 5)z\,C_{m+1}^{(3/2)}(z) - (m + 3)C_m^{(3/2)}(z)$, the [three-term recurrence](../../../../Analysis/special-functions/elementary-transcendental-functions/shifted-jacobi-and-gegenbauer-polynomials/gegenbauer-two-add.md) with $\nu = 3/2$. For every integer $i \ge 1$ the polynomial $\varphi_i(x) = x(1 - x)\,C_{i-1}^{(3/2)}(1 - 2x)$, of degree $i + 1$, satisfies

$$L_0\varphi_i = -\tfrac12 i(i + 1)\,\varphi_i.$$

## Remarks

DLMF 18.9.1 with the row $C^{(\lambda)}_n$ of Table 18.9.1, $A_n = 2(n + \lambda)/(n + 1)$, $B_n = 0$, $C_n = (n + 2\lambda - 1)/(n + 1)$, $p_0 = 1$ and $p_1 = A_0x + B_0$, gives this recurrence and these initial values for $\lambda = 3/2$, so $C_m^{(3/2)}$ is DLMF's Gegenbauer polynomial. Song and Steinrücken write $G_n(x) = -x(1 - x)P_n^{(1,1)}(2x - 1)$ with the classical Jacobi polynomial $P_n^{(1,1)}$, and state $L_0G_n = -\binom{n+2}{2}G_n$. By DLMF 18.7.1, $C_m^{(3/2)} = \frac{m + 2}{2}P_m^{(1,1)}$, and by the parity in DLMF Table 18.6.1, $C_m^{(3/2)}(-z) = (-1)^mC_m^{(3/2)}(z)$; hence $\varphi_i = (-1)^i\frac{i + 1}{2}G_{i-1}$, and their identity with $n = i - 1$ is the display. Kimura solves the forward equation $\partial_t\phi = \frac{1}{4N}\partial_x^2\bigl(x(1 - x)\phi\bigr)$, time in generations, by terms $X_i(x)e^{-i(i+1)t/4N}$ with $X_i = T^1_{i-1}(1 - 2x)$, written with Morse and Feshbach's Gegenbauer polynomials $T^1_m$, whose first four, as he lists them, are $C_0^{(3/2)}, \ldots, C_3^{(3/2)}$. His equation for $X_i$ is equivalent to $\frac12\bigl(x(1 - x)X_i\bigr)'' = -\frac12 i(i + 1)X_i$, and multiplying it by $x(1 - x)$ gives the display, in units of $2N$ generations, for $X_i$ in place of $C_{i-1}^{(3/2)}(1 - 2x)$.

With $L_01 = L_0x = 0$, the cases $n = 0, 1$ of the [moment duality with Kingman's coalescent](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-pow.md) for the neutral generator, which is $L_0$ [without mutation](mutation-generator-zero-zero.md), the polynomials $1, x, \varphi_1, \ldots, \varphi_{N-1}$ have the degrees $0, 1, \ldots, N$, so they form a basis of the polynomials of degree at most $N$ made of eigenfunctions of $L_0$.

## Depends on

- [Wright–Fisher generator with two-way mutation](mutation-generator.md)
- [Three-term recurrence for Gegenbauer polynomials](../../../../Analysis/special-functions/elementary-transcendental-functions/shifted-jacobi-and-gegenbauer-polynomials/gegenbauer-two-add.md)

## Proof depends on

- [Orthonormal normalization of shifted Jacobi polynomials](../construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/jacobi-and-gegenbauer-polynomials-on-0-1.md)

## Sources

- Y. S. Song and M. Steinrücken, "A simple method for finding explicit analytic transition densities of diffusion processes with general diploid selection", *Genetics* 190 (2012), 1117–1129, <https://doi.org/10.1534/genetics.111.136929>: Background, subsection "Gegenbauer polynomials" (the definition of $G_n$ and equation 12), and section "Diffusions with Genic Selection and No Mutation", equation 14 and the eigenvalue equation $L_0G_n = -\lambda_nG_n$ with $\lambda_n = \binom{n+2}{2}$ that follows it.
- M. Kimura, "Solution of a process of random genetic drift with a continuous model", *Proceedings of the National Academy of Sciences USA* 41 (1955), 144–150, <https://doi.org/10.1073/pnas.41.3.144>: equation (9), the equation for $X_i$ before equation (11), and equations (11) and (12), p. 147; $T^1_0, \ldots, T^1_3$ after equation (6), p. 146.
- *NIST Digital Library of Mathematical Functions*, Release 1.2.8 of 2026-09-15, <https://dlmf.nist.gov/18.7.E1>, <https://dlmf.nist.gov/18.6.T1> and <https://dlmf.nist.gov/18.9.E1>: equation 18.7.1, Table 18.6.1, and equation 18.9.1 with Table 18.9.1.
