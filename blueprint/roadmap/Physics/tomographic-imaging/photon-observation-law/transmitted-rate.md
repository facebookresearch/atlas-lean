# Transmitted Poisson rate of a ray

For rays $j \in \iota$ and a finite set of cells
$\kappa$, take nonnegative source intensities $I_0(j)$, an arbitrary real design matrix $A \in
\mathbb{R}^{\iota \times \kappa}$ and attenuation coefficients $x \in \mathbb{R}^{\kappa}$. The
transmitted rate of ray $j$ is the nonnegative real number

$$I_0(j)\, e^{-(A x)_j}.$$

For a mixture of energies, see `PhyslibExt.BiomedicalImaging.CTAttenuation.mixture_log_ne_mean`.
