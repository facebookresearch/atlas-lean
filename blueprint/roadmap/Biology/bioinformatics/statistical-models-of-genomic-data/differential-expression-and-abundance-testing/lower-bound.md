# Lower integral recursion for the rank product count

For a natural number $n$, the
functions $\underline G_k : \mathbb R \to \mathbb R$, $k \ge 0$, are defined by
$\underline G_0(\rho) = 1$ for $\rho \ge 1$, $\underline G_0(\rho) = 0$ for $\rho < 1$, and

$$\underline G_{k+1}(\rho) = \underline G_k(\rho/n) +
\int_1^{\min(\rho, n)} \underline G_k(\rho/r)\,dr,$$

where the integral is oriented, $-\int_{\min(\rho, n)}^1$ when $\min(\rho, n) < 1$, and is $0$ when
the integrand is not integrable. The recursion (3) of Heskes, Eisinga and Breitling,
BMC Bioinformatics 15 (2014) 367, has $\underline G_k(\max(1, \rho/n))$ in place of
$\underline G_k(\rho/n)$.
