# Rajan–Abbott eigenvalue spectrum theorem for Dale's law synaptic matrices

This node covers the random-matrix spectral theorem of K. Rajan and L. F. Abbott (2006) (made rigorous by T. Tao, 2013) for synaptic connectivity matrices obeying Dale's law (each neuron is either purely excitatory or purely inhibitory, so every column of the $N \times N$ synaptic matrix $J$ has a fixed sign). Let $J$ have $f N$ excitatory columns with independent entries of mean $\mu_E > 0$ and variance $\sigma_E^2 / N$, and $(1 - f) N$ inhibitory columns with independent entries of mean $-\mu_I < 0$ and variance $\sigma_I^2 / N$. Rajan and Abbott proved that as $N \to \infty$:

1. The bulk empirical spectral distribution of $J$ is supported on a disk of radius $R = \sqrt{f \sigma_E^2 + (1 - f) \sigma_I^2}$ centered at the origin, with an exact radial density strictly non-uniform (unlike Girko's uniform circular law) whenever $\sigma_E \ne \sigma_I$.
2. When excitation and inhibition are balanced ($f \mu_E = (1 - f)\mu_I$), the mean-field rank-one perturbation has eigenvalue $0$ (leaving no large real outlier); when unbalanced, a single real outlier eigenvalue appears at $\lambda_{\mathrm{out}} = N(f\mu_E - (1 - f)\mu_I)$ (with refined outlier locations when row sums are fixed).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the $N \times N$ Dale's-law random synaptic ensemble $J = M + X$ with column-dependent means $(\mu_E, -\mu_I)$ and variances $(\sigma_E^2/N, \sigma_I^2/N)$.
2. Computation of the limiting radial eigenvalue density $\rho(r)$ on the disk $|z| \le \sqrt{f\sigma_E^2 + (1-f)\sigma_I^2}$ via quaternionic/Hermitization resolvent equations (Rajan–Abbott, 2006; Tao, 2013).
3. Exact characterization of the outlier eigenvalue spectrum under balanced vs. unbalanced excitation–inhibition.

## Sources

- K. Rajan and L. F. Abbott, "Eigenvalue spectra of random matrices for neural networks", *Physical Review Letters* 97 (2006), 188104.
- T. Tao, "Outliers in the spectrum of iid matrices with bounded rank perturbations", *Probability Theory and Related Fields* 155 (2013), 231–263.
