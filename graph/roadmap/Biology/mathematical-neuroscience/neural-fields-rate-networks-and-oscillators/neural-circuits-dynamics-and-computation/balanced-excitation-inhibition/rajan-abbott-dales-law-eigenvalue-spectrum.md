# Rajan–Abbott Dale's-law eigenvalue spectrum

This node covers the eigenvalue spectra of random synaptic matrices obeying Dale's law that K. Rajan and L. F. Abbott (2006) computed, together with the rigorous results that now cover parts of that computation. Under Dale's law each neuron is either purely excitatory or purely inhibitory, so every column of the $N \times N$ synaptic matrix $J$ has a fixed sign. Write $J = M + X$, where $X$ has independent zero-mean entries with variance $\sigma_E^2 / N$ in the $f N$ excitatory columns and $\sigma_I^2 / N$ in the $(1 - f) N$ inhibitory columns, and $M$ is the rank-one matrix of column means, $\mu_E > 0$ in every excitatory column and $-\mu_I < 0$ in every inhibitory one. Rajan and Abbott computed that, as $N \to \infty$:

1. The bulk of the spectrum fills the disk of radius $R = \sqrt{f \sigma_E^2 + (1 - f) \sigma_I^2}$ centred at the origin, with a radially symmetric density that, unlike the uniform density of the circular law, is not uniform when $\sigma_E \ne \sigma_I$. Cook, Hachem, Najim, and Renfrew (2018, Theorem 3.1 and Remark 3.1) proved this limit for matrices with a variance profile, which include this two-population column profile.
2. The only nonzero eigenvalue of $M$ is the sum of the column means, $N(f\mu_E - (1 - f)\mu_I)$. If the rows of $X$ sum to zero, adding $M$ moves exactly one zero eigenvalue of $X$ to $N(f\mu_E - (1 - f)\mu_I)$ and leaves the rest of the spectrum unchanged, so an unbalanced network has a single real outlier there and a balanced one ($f\mu_E = (1 - f)\mu_I$) has none. Balanced means alone do not remove outliers: the balanced $M$ is nilpotent but large, and a large bounded-rank perturbation of an iid matrix can create many outliers. In the equal-variance case $\sigma_E = \sigma_I$, Tao (2013, Theorem 1.13 and Corollary 1.14) proved that imposing zero row sums on the balanced matrix removes them: the spectrum obeys the circular law with no outliers.

## Depends on

- [Dale's law](../../../part-01/part-03/balanced-and-semi-balanced-network-states/dales-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the $N \times N$ Dale's-law random synaptic ensemble $J = M + X$ with column-dependent means $(\mu_E, -\mu_I)$ and variances $(\sigma_E^2/N, \sigma_I^2/N)$.
2. Rajan and Abbott's computation of the limiting radial eigenvalue density on the disk $|z| \le \sqrt{f\sigma_E^2 + (1-f)\sigma_I^2}$, and its rigorous form as a deterministic equivalent for variance profiles (Cook, Hachem, Najim, and Renfrew, 2018).
3. Outliers: the exact identity by which zero row sums turn the column means into a single eigenvalue shift to $N(f\mu_E - (1 - f)\mu_I)$, and Tao's theorem that balanced, row-sum-zero iid matrices have no outliers.

## Sources

- K. Rajan and L. F. Abbott, "Eigenvalue spectra of random matrices for neural networks", *Physical Review Letters* 97 (2006), 188104.
- T. Tao, "Outliers in the spectrum of iid matrices with bounded rank perturbations", *Probability Theory and Related Fields* 155 (2013), 231–263.
- N. Cook, W. Hachem, J. Najim, and D. Renfrew, "Non-Hermitian random matrices with a variance profile (I): deterministic equivalents and limiting ESDs", *Electronic Journal of Probability* 23 (2018).
