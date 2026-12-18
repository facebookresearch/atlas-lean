# Dirichlet–multinomial conjugacy for the contact prior

Let $e$ enumerate the bin pairs as
$0, \dots, n$, let $N$ be the number of reads, let the spline estimates satisfy
$\mathrm{Spline}(j, k) \ge 0$ for every bin pair, and let $z_1, \dots, z_N$ be true origins, with
counts $n_{(j,k)} = \sum_{i=1}^N Z_{i,(j,k)}$ and
$\gamma_{(j,k)} = N \cdot \mathrm{Spline}(j, k) + 1$.
The contact prior $\mathrm{Dir}(\gamma \circ e^{-1})$ weighted by the likelihood
$\theta \mapsto \prod_m \max(\theta_m, 0)^{n_{e^{-1}(m)}}$ of the origins equals

$$\frac{B(\gamma \circ e^{-1} + n \circ e^{-1})}{B(\gamma \circ e^{-1})}\,
\mathrm{Dir}(\gamma \circ e^{-1} + n \circ e^{-1}),$$

where $B$ is the multivariate Beta function; the posterior parameters are
$N \cdot \mathrm{Spline}(j, k) + 1 + n_{(j,k)}$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", posterior display before the E-step.
