# Local share truncation: the truncation target

For widths $\ell$, $\ell_x$, $\ell_D$ and a
residue $x$ modulo $2^\ell$, identified with its representative in $[0, 2^\ell)$: the residue of
$\lfloor x / 2^{\ell_D} \rfloor$ modulo $2^\ell$ if $x \le 2^{\ell_x}$, and the residue of
$2^\ell - \lfloor (2^\ell - x) / 2^{\ell_D} \rfloor$ modulo $2^\ell$ otherwise.

## Sources

- Mohassel and Zhang, *SecureML*, IEEE S&P 2017, §IV-A: $z = z_1 2^{\ell_D} + z_2$ with $0 \le z_2 < 2^{\ell_D}$ truncates to $z_1$, a negative number $z$, represented as $2^\ell - |z|$, truncates to $2^\ell - \lfloor |z| \rfloor$, and Theorem 1 takes $x$ in $[0, 2^{\ell_x}] \cup [2^\ell - 2^{\ell_x}, 2^\ell)$.
