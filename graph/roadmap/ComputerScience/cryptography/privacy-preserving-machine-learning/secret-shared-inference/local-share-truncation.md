# Local truncation of two-party additive shares

Let $\ell,\ell_x,\ell_D$ be nonnegative integers (Mohassel and Zhang assume $\ell > \ell_x + 1$ and $\ell_D \le \ell_x$; dropping both bounds is derived here). Let $x\in\mathbb{Z}_{2^\ell}$ represent an integer of absolute value at most $2^{\ell_x}$. For a uniform additive sharing of $x$, the sum of the two shares truncated locally by $\ell_D$ bits equals the truncation of $x$ up to $\pm1$ modulo $2^\ell$, except with probability at most $2^{\ell_x+1-\ell}$.

Identify residues modulo $2^\ell$ with their representatives in $[0,2^\ell)$, so $x\in[0,2^{\ell_x}]\cup[2^\ell-2^{\ell_x},2^\ell)$. Take [additive shares](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/additive-secret-sharing.md) $x_0=\sigma$ and $x_1=x-\sigma$ with $\sigma$ uniform in $\mathbb{Z}_{2^\ell}$. Equivalently, $x_0=x+r$ and $x_1=-r$ for the uniform residue $r=\sigma-x$.

Define the target $\lfloor x\rfloor=\lfloor x/2^{\ell_D}\rfloor$ if $x\le2^{\ell_x}$ and $\lfloor x\rfloor=(2^\ell-\lfloor(2^\ell-x)/2^{\ell_D}\rfloor)\bmod2^\ell$ otherwise. The parties set, without interaction,

$$
\tilde x_0=\lfloor x_0/2^{\ell_D}\rfloor,\qquad \tilde x_1=\big(2^\ell-\lfloor(2^\ell-x_1)/2^{\ell_D}\rfloor\big)\bmod2^\ell ,
$$

where in $2^\ell-x_1$ the representative $x_1=0$ is read as $2^\ell$. Then, with probability at least $1-2^{\ell_x+1-\ell}$ over $r$,

$$
\tilde x_0+\tilde x_1\equiv\lfloor x\rfloor+e\pmod{2^\ell}\quad\text{for some }e\in\{-1,0,1\};
$$

the statement holds whenever $2^{\ell_x}\le r<2^\ell-2^{\ell_x}$.

## Sources

- Payman Mohassel, Yupeng Zhang, "SecureML: A System for Scalable Privacy-Preserving Machine Learning", IEEE Symposium on Security and Privacy 2017, DOI 10.1109/SP.2017.12, [conference copy](https://www.ieee-security.org/TC/SP2017/papers/466.pdf), §IV-A, Theorem 1 (PDF p. 7) and Appendix B (PDF p. 17) (not read; unverified).
