# Log-normal and Junge power-law aerosol size distributions

The log-normal and Junge power-law aerosol number distributions are defined here, per unit volume and per unit column area, together with their radial moments $\int r^k\,dN$, which take closed forms for both families.

**Log-normal distribution.** For total number $N_t > 0$ per unit volume, median radius $r_g > 0$ and geometric standard deviation $\sigma_g > 1$, the log-normal number distribution is defined by

$$
\frac{dN}{d\ln r} = \frac{N_t}{\sqrt{2\pi}\,\ln\sigma_g}\exp\!\left(-\frac{(\ln r - \ln r_g)^2}{2\ln^2\sigma_g}\right), \qquad r > 0 .
$$

Its integral over $\ln r \in \mathbb{R}$ is $N_t$, and for every real $k$ its $k$-th radial moment is $\int_0^\infty r^k\,dN = N_t\,r_g^k\exp(\tfrac12 k^2\ln^2\sigma_g)$, the moment generating function of a normal variable in $\ln r$. Atmospheric aerosol is usually described by a sum of several such modes.

**Junge distribution.** For constants $C > 0$ and $\nu > 0$ and radii $0 < r_1 < r_2$, the Junge power law is defined by $n(r) = dN/dr = C\,r^{-(\nu+1)}$ on $[r_1, r_2]$ and $0$ elsewhere, equivalently $dN/d\log r \propto r^{-\nu}$. Its radial moments are

$$
\int_{r_1}^{r_2} r^k\,n(r)\,dr = \begin{cases} C\,\dfrac{r_2^{k-\nu} - r_1^{k-\nu}}{k - \nu}, & k \ne \nu, \\ C\ln(r_2/r_1), & k = \nu . \end{cases}
$$

The scale-free idealization takes $r_1 = 0$ and $r_2 = \infty$, where the number itself diverges and only suitably weighted integrals are finite.

**Column distributions.** For a layer with volume distribution $n(r, z)$, the column number distribution is defined as $n_{\mathrm{col}}(r) = \int n(r, z)\,dz$, in particles per unit area per unit radius. A column Junge distribution is $n_{\mathrm{col}}(r) = C_{\mathrm{col}}\,r^{-(\nu+1)}$, with $C_{\mathrm{col}} > 0$ a power-law coefficient rather than a total number.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 8.1
- H. R. Pruppacher and J. D. Klett, Microphysics of Clouds and Precipitation, 2nd ed., Springer (2010), Section 8.2.9, [DOI:10.1007/978-0-306-48100-0](https://doi.org/10.1007/978-0-306-48100-0)
