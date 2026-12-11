# Complex Laplace–Mellin Gamma integral

For complex parameters $a, z \in \mathbb{C}$ in the open right half-plane $\mathrm{Re}(a) > 0$ and $\mathrm{Re}(z) > 0$, the improper Laplace–Mellin integral of $t^{a-1}e^{-zt}$ over $(0, \infty)$ evaluates to $z^{-a}\Gamma(a)$.

Let $a, z \in \mathbb{C}$ satisfy $\mathrm{Re}(a) > 0$ and $\mathrm{Re}(z) > 0$. Then $t \mapsto t^{a-1}e^{-zt}$ is Bochner integrable on $(0, \infty)$ and

$$
\int_0^\infty t^{a-1} e^{-z t}\,dt = z^{-a}\,\Gamma(a),
$$

where $z^{-a} = \exp(-a\log z)$ uses the principal branch of the complex logarithm on $\mathrm{Re}(z) > 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For positive real $z = r > 0$, the identity follows from the substitution $u = r t$ in Euler's integral representation of $\Gamma(a)$. On the open convex right half-plane $\{w \in \mathbb{C} : \mathrm{Re}(w) > 0\}$, differentiation under the integral sign (dominated locally by $t^{\mathrm{Re}(a)} e^{-(\mathrm{Re}(w_0)/2)t}$) shows that $w \mapsto \int_0^\infty t^{a-1}e^{-wt}\,dt$ is holomorphic, and $w \mapsto w^{-a}\Gamma(a)$ is holomorphic on the same domain since the principal logarithm is holomorphic on the slit plane. By the identity theorem, the two holomorphic functions coincide on the entire open right half-plane because they agree on $(0, \infty)$.

## Sources

- NIST Digital Library of Mathematical Functions (DLMF), §5.9, Eq. 5.9.1. [DLMF 5.9](https://dlmf.nist.gov/5.9)
