# Debye Form Factor of a Gaussian Coil

The orientationally averaged single-chain scattering function of an ideal Gaussian coil with radius of gyration $R_g$ is the Debye function $P(q)=2\big(e^{-x}+x-1\big)/x^2$ with $x=q^2R_g^2$, which satisfies the Guinier law $P=1-x/3+O(x^2)$ and decays like $2/x$ at large $x$.

Let $N>0$ and $b>0$, and let $R(s)$, $s\in[0,N]$, be a continuous Gaussian chain in $\mathbb{R}^3$: a Brownian path with independent increments, $R(s)-R(t)$ a centered isotropic Gaussian vector with $\langle|R(s)-R(t)|^2\rangle=b^2|s-t|$. Its mean-square radius of gyration is $R_g^2=Nb^2/6$. For a scattering vector $q\in\mathbb{R}^3$ define

$$
P(q)=\frac{1}{N^2}\int_0^N\int_0^N\Big\langle e^{\,i\,q\cdot(R(s)-R(t))}\Big\rangle\,ds\,dt .
$$

Then, with $x=|q|^2R_g^2$:

1. $P(q)$ depends only on $|q|$, and for $x>0$

    $$
    P(q)=\frac{2\big(e^{-x}+x-1\big)}{x^2},
    $$

    with $P(0)=1$.

2. $P$ is strictly decreasing in $x\in[0,\infty)$ and $0<P\le 1$.

3. (Guinier regime) $P(q)=1-\frac{x}{3}+\frac{x^2}{12}+O(x^3)$ as $x\to 0$.

4. (Large $q$) $P(q)=\frac{2}{x}-\frac{2}{x^2}+O\!\left(\frac{e^{-x}}{x^2}\right)$ as $x\to\infty$; in particular $xP(q)\to 2$.

## Context

The Debye function is the basic tool for determining polymer size and molecular weight from light, X-ray and neutron scattering. It is the single-chain correlation function used in the random-phase approximation for polymer blends and block copolymers.

## Depends on

None.

## Proof depends on

None.

## Expansion

For an isotropic Gaussian vector with $\langle|r|^2\rangle=b^2|s-t|$ each Cartesian component has variance $b^2|s-t|/3$, so $\langle e^{iq\cdot r}\rangle=\exp(-|q|^2b^2|s-t|/6)$, which depends only on $|q|$. The double integral of $e^{-\alpha|s-t|}$ over $[0,N]^2$ equals $2(\alpha N+e^{-\alpha N}-1)/\alpha^2$, and $\alpha N=|q|^2R_g^2=x$ gives item 1; $R_g^2=\frac{1}{2N^2}\int\int\langle|R(s)-R(t)|^2\rangle=Nb^2/6$. Monotonicity follows from writing $P=\int_0^1 2(1-u)e^{-xu}\,du$, and items 3 and 4 are Taylor expansion and the exact form. Prerequisites: the characteristic function of a Gaussian vector and an elementary double integral.

## Sources

- P. Debye, Molecular-weight determination by light scattering, J. Phys. Colloid Chem. 51 (1947) 18-32, [doi:10.1021/j150451a002](https://doi.org/10.1021/j150451a002)
