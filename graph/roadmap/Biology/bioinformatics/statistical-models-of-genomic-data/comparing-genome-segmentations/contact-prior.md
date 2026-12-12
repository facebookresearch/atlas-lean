# Contact-probability prior

Let $e$ enumerate the bin pairs as $0, \dots, n$, let $N$ be the
number of reads and $\mathrm{Spline}$ the spline estimates. The contact prior is the Dirichlet
distribution $\mathrm{Dir}(\gamma_{e^{-1}(0)}, \dots, \gamma_{e^{-1}(n)})$ on $\mathbb R^{n+1}$,
with $\gamma_{(j,k)} = N \cdot \mathrm{Spline}(j, k) + 1$; coordinate $m$ is the contact
probability of the bin pair $e^{-1}(m)$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", Eq. 2 and the density display after it.
