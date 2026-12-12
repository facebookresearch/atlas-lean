# Adding a sample to the consistent group adds its counts

For origins `Z`, indicators `E`,
a sample `d` and an isoform `j`, the pooled count of `j` with `E d` set to `true` is the pooled
count with `E d` set to `false` plus the count `n_j^{(d)}` of sample `d`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.5, `B_1` with `E_d = 1` and with `E_d = 0` in (2.3).
