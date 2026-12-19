# Stoner Criterion for Itinerant Ferromagnetism

In mean-field theory of an itinerant band with contact interaction $I$, the curvature of the energy in the magnetization at the paramagnetic point has the sign of $1-IN(E_F)$, so the paramagnet is unstable when $IN(E_F)>1$ and the susceptibility is Stoner-enhanced by $(1-IN(E_F))^{-1}$.

Let $N:\mathbb R\to[0,\infty)$ be the density of states per spin and per site, locally integrable, continuous at $E_F$ with $N(E_F)>0$. Fix the electron density $n$ per site at zero temperature, and let $E_F$ be defined by $2\int_{-\infty}^{E_F}N(E)\,dE=n$. For spin densities $n_\sigma$ define Fermi levels $E_\sigma$ by $\int_{-\infty}^{E_\sigma}N\,dE=n_\sigma$ and the mean-field energy per site, with interaction $I>0$, magnetization $m=n_\uparrow-n_\downarrow$ and magnetic field $B$,

$$
\mathcal E_B(m)=\sum_{\sigma}\int_{-\infty}^{E_\sigma}E\,N(E)\,dE+I\,n_\uparrow n_\downarrow-\mu_BBm,\qquad n_{\uparrow,\downarrow}=\frac{n\pm m}{2} .
$$

Assume the band integrals converge and that the Fermi levels are uniquely defined near $m=0$.

**Theorem.** $\mathcal E_0$ is twice differentiable at $m=0$, with $\mathcal E_0'(0)=0$ and

$$
\mathcal E_0''(0)=\frac{1-IN(E_F)}{2N(E_F)} .
$$

Hence if $IN(E_F)>1$ the paramagnetic state $m=0$ is a strict local maximum of $\mathcal E_0$ along $m$, so a uniform spin polarization lowers the energy, while if $IN(E_F)<1$ it is a strict local minimum. In the latter case the linear response of the minimizing magnetization is

$$
\chi=\lim_{B\to0}\frac{\mu_Bm(B)}{B}=\frac{\chi_P}{1-IN(E_F)},\qquad\chi_P=2\mu_B^{2}N(E_F),
$$

which diverges as $IN(E_F)\to1^{-}$.

## Context

The Stoner criterion explains why iron, cobalt and nickel are ferromagnetic while most metals are not, linking magnetism to a high density of states at the Fermi level, and the Stoner enhancement explains the large paramagnetic susceptibilities of nearly ferromagnetic metals such as palladium.

## Depends on

None.

## Proof depends on

None.

## Expansion

By the fundamental theorem of calculus, $dE_\sigma/dn_\sigma=1/N(E_\sigma)$ and $\frac{d}{dn_\sigma}\int^{E_\sigma}EN\,dE=E_\sigma$, so the kinetic part has second derivative $\tfrac14\sum_\sigma 1/N(E_\sigma)$ in $m$, equal to $1/(2N(E_F))$ at $m=0$. The interaction $I(n^{2}-m^{2})/4$ contributes $-I/2$. Symmetry under $m\mapsto-m$ gives $\mathcal E_0'(0)=0$, and the sign of $\mathcal E_0''(0)$ decides local stability; in the marginal case $IN(E_F)=1$ higher derivatives decide. For small $B$, the minimizer satisfies $\mathcal E_0''(0)\,m\approx\mu_BB$ by the implicit function theorem, giving $\chi$. Prerequisites are differentiation of parameter-dependent integrals with continuous integrands, the inverse-function theorem for the Fermi levels, and the second-derivative test.

## Sources

- E. C. Stoner, Collective electron ferromagnetism, Proc. R. Soc. Lond. A 165 (1938) 372–414. [doi:10.1098/rspa.1938.0066](https://doi.org/10.1098/rspa.1938.0066)
