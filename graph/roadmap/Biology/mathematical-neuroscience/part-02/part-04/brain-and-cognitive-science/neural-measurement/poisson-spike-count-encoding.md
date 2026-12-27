# Poisson spike-count encoding

For finitely many bins or recording channels, let `Δ i ≥ 0`
be the exposure in seconds and `r s i ≥ 0` the average rate under stimulus `s`. Under the response
law `P s`, assume the natural-number counts `N s i` are independent and have Poisson laws with
means `Δ i * r s i`. Then the probability of every count vector `n` is
`∏ i, poissonLik (Δ i * r s i) (n i)`, where `poissonLik m n = exp (-m) * m ^ n / n!`.

The family `P` specifies response laws given each stimulus; independence is assumed separately
under each `P s`. For bins of one neuron this excludes spike-history effects, and for simultaneous
channels it is an additional conditional-independence assumption. When every mean `Δ i * r s i` is strictly positive, the likelihood is positive and log scores are finite for every count vector; at mean `0`, the factor `poissonLik 0 k` is `1` for `k = 0` and `0` for `k > 0`. No
nonemptiness of the finite index type is required.

## Sources

- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics* (Cambridge University Press, 2014), §10.2.1, Eqs. (10.21)–(10.23), https://neuronaldynamics.epfl.ch/online/Ch10.S2.html; §11.3.1, Fig. 11.10, https://neuronaldynamics.epfl.ch/online/Ch11.S3.html.

The finite-channel formula, including zero means, is derived here from the independent Poisson laws.
