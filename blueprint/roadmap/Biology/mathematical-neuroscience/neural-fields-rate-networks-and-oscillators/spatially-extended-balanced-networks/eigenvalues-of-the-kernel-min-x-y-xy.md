# Eigenvalues of the kernel min(x,y)-xy

This page concerns the connectivity kernel of the example network on the unit interval. In this network, the connection probability is proportional to min(x,y)−xy. The page asks for the spectrum of the integral operator with this kernel.

**Setting.** On $\Omega=[0,1]$, the example network has connection probabilities $p_{ab}(x,y)=12\bar p_{ab}(\min(x,y)-xy)$. Here $\bar p_{ab}=\iint p_{ab}(x,y)\,dx\,dy$ is the network-averaged connection probability from population $b$ to population $a$. Let $k(x,y)=\min(x,y)-xy$. Let $\mathcal K$ be the integral operator $(\mathcal K r)(x)=\int_0^1k(x,y)\,r(y)\,dy$ on $L^2([0,1])$.

**Lemma.** The kernel $k(x,y)=\min(x,y)-xy$ has eigenvalues $\mu_m=1/(m^2\pi^2)$ and eigenfunctions $\sqrt2\sin(m\pi x)$, for $m=1,2,\dots$. That is, $\mathcal K\phi_m=\mu_m\phi_m$ with $\phi_m(x)=\sqrt2\sin(m\pi x)$, and the $\phi_m$ are orthonormal.

## Sources

- C. Ebsch, R. Rosenbaum, "Spatially extended balanced networks without translationally invariant connectivity", Journal of Mathematical Neuroscience 10 (2020), section "Comparison of mean-field theory to spiking network simulations", eigenvalues and eigenfunctions of the operator $\mathcal K$ stated before Eq. (14), <https://doi.org/10.1186/s13408-020-00085-w>, PMCID PMC7221049.
