# Prior probability of the consistent-group indicators

For indicators `E` and `γ`,

$$P(E \mid \gamma) = \prod_d \gamma^{E_d} (1 - \gamma)^{1 - E_d},$$

the probability of `E` when the `E_d` are independent Bernoulli(`γ`) variables and
`0 ≤ γ ≤ 1`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.3 (`E_d | γ ∼ Bernoulli(γ)`) and Section 2.4 (the factor `P(E | γ)`).
