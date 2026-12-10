# Correctness of SLH-DSA hypertree signatures

With the parameters of the [hypertree](hypertree-signatures.md) ($h = d \cdot h'$), for every $\mathrm{SK.seed}$ and $\mathrm{PK.seed}$, every $\mathit{idx}_{tree} < 2^{h - h'}$, every $\mathit{idx}_{leaf} < 2^{h'}$ and every $n$-byte message $M$,

$$
\mathrm{ht\_verify}\big(M,\ \mathrm{ht\_sign}(M, \mathrm{SK.seed}, \mathrm{PK.seed}, \mathit{idx}_{tree}, \mathit{idx}_{leaf}),\ \mathrm{PK.seed},\ \mathit{idx}_{tree},\ \mathit{idx}_{leaf},\ \mathrm{root}(d-1, 0)\big) = \mathrm{true}.
$$

Moreover $l_j < 2^{h'}$ and $t_j = \lfloor \mathit{idx}_{tree} / 2^{j h'} \rfloor < 2^{(d-1-j) h'}$ for $j < d$, so $t_{d-1} = 0$, and the value signed at each layer $j \ge 1$ is $r_{j-1} = \mathrm{root}(j-1, t_{j-1})$, the root of the XMSS tree below, whatever $M$ is.

## Proof sketch

The bounds follow from $t_j = \lfloor t_0 / 2^{j h'} \rfloor$ and $t_0 < 2^{(d-1) h'}$. Each $\Sigma_j$ has $(h' + \mathrm{len}) n$ bytes, so splitting the signature returns the blocks signing wrote; then $\nu_j = r_j$ for $j < d-1$ by induction, since both are xmss_pkFromSig of the same arguments. At the top layer $\nu_{d-1}$ is reconstructed from an honest XMSS signature of $\nu_{d-2}$ (of $M$ when $d = 1$) for leaf $l_{d-1}$ of tree $t_{d-1} = 0$, so it is $\mathrm{root}(d-1, 0)$ by XMSS correctness. The same correctness at layer $j$ gives $r_j = \mathrm{root}(j, t_j)$.

## Depends on

- [SLH-DSA hypertree signatures](hypertree-signatures.md)

## Proof depends on

- [Correctness of XMSS public-key reconstruction](xmss-reconstruction-correctness.md)

## Sources

- National Institute of Standards and Technology, "Stateless Hash-Based Digital Signature Standard", Federal Information Processing Standards Publication 205, 2024, doi:10.6028/NIST.FIPS.205, <https://doi.org/10.6028/NIST.FIPS.205>: Section 7 (Algorithms 12 and 13), Section 9.1 (Algorithm 18).
