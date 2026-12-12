# Local share truncation: party one's truncated share

For widths $\ell$, $\ell_D$ and a
residue $x_1$ modulo $2^\ell$, identified with its representative in $(0, 2^\ell]$ (so $x_1 = 0$
is read as $2^\ell$), the residue of $2^\ell - \lfloor (2^\ell - x_1) / 2^{\ell_D} \rfloor$
modulo $2^\ell$.

## Sources

- Mohassel and Zhang, *SecureML*, IEEE S&P 2017, §IV-A, Theorem 1 (the truncated share $2^\ell - \lfloor 2^\ell - x_1 \rfloor$); its proof in Appendix B takes $x_1 = 2^\ell - r$.
