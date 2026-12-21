# Residual spread for an LWE secret candidate

Fix a dimension $n\ge 1$ and a modulus $q\ge 2$. For $N\ge 2$ LWE samples $(a_i,b_i)\in\mathbb Z_q^n\times\mathbb Z_q$ sharing a secret, the residual of a candidate $s'\in\mathbb Z_q^n$ on row $i$ is

$$
R_i=b_i-a_i\cdot s'\quad\text{in }\mathbb Z_q,\qquad 1\le i\le N.
$$

This is the sign convention of SALSA §4.1 and SALSA PICANTE Appendix A.2. SALSA §4.4 and SALSA PICANTE §4.3 use $-R_i$ instead.

For given integer representatives $r_i$ of the $R_i$, the verification statistic in SALSA PICANTE Appendix A.2 is the sample standard deviation

$$
\sigma_{\mathrm{emp}}=\sqrt{\frac{1}{N-1}\sum_{i=1}^{N}(r_i-\bar r)^2},\qquad
\bar r=\frac{1}{N}\sum_{i=1}^{N}r_i.
$$

The appendix takes the original $N=4n$ samples. It does not specify which integer representatives to use.

## Depends on

- [LWE with a prescribed secret distribution](../small-and-sparse-secret-lwe/lwe-with-a-secret-distribution.md)

## Proof depends on

None.

## Sources

- Emily Wenger, Mingjie Chen, François Charton and Kristin Lauter, [*SALSA: Attacking Lattice Cryptography with Transformers*](https://proceedings.neurips.cc/paper_files/paper/2022/file/e28b3369186459f57c94a9ec9137fac9-Paper-Conference.pdf), NeurIPS 2022, proceedings PDF, §§4.1 and 4.4, pp. 4–5 (residual signs and verification by spread); [arXiv:2207.04785v2](https://arxiv.org/pdf/2207.04785v2), §§4.1 and 4.4, pp. 5–6.
- Cathy Li, Jana Sotáková, Emily Wenger, Mohamed Malhou, Evrard Garcelon, François Charton and Kristin Lauter, *Salsa Picante: a machine learning attack on LWE with binary secrets*, [arXiv:2303.04178v3](https://arxiv.org/pdf/2303.04178v3), 2023, §4.3, p. 7 (verification on the original samples and the opposite sign), Appendix A.2, p. 15 (residuals, sample size and statistic). [ACM CCS 2023 edition](https://doi.org/10.1145/3576915.3623076) (not read; unverified).
