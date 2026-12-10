# Local share truncation: party zero's truncated share

For widths $\ell$, $\ell_D$ and a
residue $x_0$ modulo $2^\ell$, identified with its representative in $[0, 2^\ell)$, the residue
of $\lfloor x_0 / 2^{\ell_D} \rfloor$ modulo $2^\ell$.

## Sources

- Mohassel and Zhang, *SecureML*, IEEE S&P 2017, §IV-A: $z = z_1 2^{\ell_D} + z_2$ with $0 \le z_2 < 2^{\ell_D}$ truncates to $\lfloor z \rfloor = z_1$, and Theorem 1 truncates $x_0$ to $\lfloor x_0 \rfloor$.
