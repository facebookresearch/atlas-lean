# Chandrasekhar H-function and Ambartsumian invariance

For a semi-infinite plane-parallel atmosphere that scatters isotropically, Ambartsumian's invariance principle reduces diffuse reflection to Chandrasekhar's nonlinear $H$-equation. This gives closed-form expressions for the emergent intensity, the plane albedo and the spherical (Bond) albedo.

Consider a semi-infinite, plane-parallel, homogeneous atmosphere with isotropic scattering and single-scattering albedo $\varpi_0\in(0,1]$. Parallel radiation of net flux $\pi F$ per unit area normal to the beam falls on the top at direction cosine $\mu_0\in(0,1]$. Write the diffusely reflected intensity in direction $\mu\in(0,1]$ as $I(\mu;\mu_0)=\frac{F}{4\mu}S(\mu,\mu_0)$.

1. (Ambartsumian invariance.) Adding a thin layer of the same material on top leaves the reflected field unchanged. This forces the scattering function to satisfy

    $$
    \Big(\frac{1}{\mu}+\frac{1}{\mu_0}\Big)S(\mu,\mu_0)=\varpi_0\Big(1+\frac12\int_0^1S(\mu,\mu')\frac{d\mu'}{\mu'}\Big)\Big(1+\frac12\int_0^1S(\mu'',\mu_0)\frac{d\mu''}{\mu''}\Big).
    $$

2. (Chandrasekhar's $H$-equation.) Consequently

    $$
    S(\mu,\mu_0)=\varpi_0\frac{\mu\mu_0}{\mu+\mu_0}H(\mu)H(\mu_0),\qquad H(\mu)=1+\frac12\int_0^1S(\mu,\mu')\frac{d\mu'}{\mu'},
    $$

    where $H:[0,1]\to[1,\infty)$ solves

    $$
    H(\mu)=1+\frac{\varpi_0}{2}\,\mu\,H(\mu)\int_0^1\frac{H(\mu')}{\mu+\mu'}\,d\mu'.
    $$

    The physical solution is the unique continuous solution that satisfies the moment identity

    $$
    \int_0^1H(\mu)\,d\mu=\frac{2}{\varpi_0}\Big(1-\sqrt{1-\varpi_0}\Big).
    $$

    It is positive and increasing, and it has the closed-form representation

    $$
    \ln H(\mu)=-\frac{\mu}{\pi}\int_0^\infty\ln\Big(1-\frac{\varpi_0\arctan t}{t}\Big)\frac{dt}{1+\mu^2t^2}.
    $$

3. (Emergent reflectance and albedos.) The reflected intensity is

    $$
    I(\mu;\mu_0)=\frac{F}{4}\,\varpi_0\,\frac{\mu_0}{\mu+\mu_0}\,H(\mu)H(\mu_0).
    $$

The plane albedo for incidence $\mu_0$ and the spherical (Bond) albedo of a planet covered by such an atmosphere are

$$
A_p(\mu_0)=1-\sqrt{1-\varpi_0}\,H(\mu_0),\qquad A_B=2\int_0^1A_p(\mu_0)\,\mu_0\,d\mu_0=1-2\sqrt{1-\varpi_0}\int_0^1H(\mu)\,\mu\,d\mu.
$$

In the conservative case $\varpi_0=1$, all incident energy is reflected: $A_p\equiv1$ and $A_B=1$.

## Depends on

- [Explicit solution of the nonscattering transfer equation](../radiative-transfer-without-scattering/explicit-form.md)
- [Well-posedness of radiative transfer in a scattering gray slab](../../../Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md)

## Proof depends on

- [Well-posedness of radiative transfer in a scattering gray slab](../../../Analysis/partial-differential-equations/radiative-transfer-in-a-gray-slab/well-posedness-of-radiative-transfer-in-a-scattering-gray-slab.md)

## Sources

- V. A. Ambartsumian, Diffuse reflection of light by a foggy medium, *Comptes Rendus (Doklady) de l'Académie des Sciences de l'URSS* 38 (1943).
- S. Chandrasekhar, *Radiative Transfer*, Clarendon Press, Oxford, 1950, pp. 498-498, [DOI:10.1002/qj.49707633016](https://doi.org/10.1002/qj.49707633016).
- R. T. Pierrehumbert, *Principles of Planetary Climate*, Cambridge University Press, 2010.
