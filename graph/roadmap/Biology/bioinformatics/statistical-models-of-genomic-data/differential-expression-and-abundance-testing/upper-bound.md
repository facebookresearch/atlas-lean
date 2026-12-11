# Upper integral recursion for the rank product count

For a natural number $n$, the
functions $\overline G_k : \mathbb R \to \mathbb R$, $k \ge 0$, are defined by
$\overline G_0(\rho) = 1$ for $\rho \ge 1$, $\overline G_0(\rho) = 0$ for $\rho < 1$, and

$$\overline G_{k+1}(\rho) = \overline G_k(\rho) +
\int_1^{\min(\rho, n)} \overline G_k(\rho/r)\,dr,$$

where the integral is oriented, $-\int_{\min(\rho, n)}^1$ when $\min(\rho, n) < 1$, and is $0$ when
the integrand is not integrable. This is the recursion (2) of Heskes, Eisinga and Breitling,
BMC Bioinformatics 15 (2014) 367.
