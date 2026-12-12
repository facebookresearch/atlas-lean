# Burton–Cabrera–Frank Spiral Growth Rate Law

A crystal face growing by a screw-dislocation spiral, fed by adatom surface diffusion to a train of equidistant steps, advances at $R=C(\sigma^2/\sigma_1)\tanh(\sigma_1/\sigma)$, which is parabolic in the supersaturation $\sigma$ when $\sigma\ll\sigma_1$ and linear when $\sigma\gg\sigma_1$.

Model. Let $h>0$ be the step height, $x_s>0$ the mean adatom surface diffusion length, $\tau>0$ the adatom residence time, $n_{e}>0$ the equilibrium adatom density and $\sigma>0$ the supersaturation of the ambient phase. Steps are straight, parallel and equidistant with spacing $y_0>0$, act as perfect sinks, and move slowly compared with terrace diffusion. The relative adatom undersaturation $\psi(x)=\sigma-(n(x)-n_e)/n_e$ on a terrace $0\le x\le y_0$ satisfies

$$
x_s^2\,\psi''(x)=\psi(x),\qquad \psi(0)=\psi(y_0)=\sigma .
$$

Spiral spacing. For a spiral emitted by a screw dislocation, the step spacing is proportional to the critical two-dimensional nucleus radius $\rho_c=\gamma_{\mathrm{st}}\Omega_a/(k_BT\sigma)$, where $\gamma_{\mathrm{st}}$ is the step free energy per length and $\Omega_a$ the area per molecule; BCF's estimate is $y_0=19\rho_c$, so that

$$
\sigma_1:=\frac{\sigma y_0}{2x_s}
$$

is independent of $\sigma$. Claim. The terrace problem has the unique solution $\psi(x)=\sigma\cosh((x-y_0/2)/x_s)/\cosh(y_0/(2x_s))$, the step velocity is $v=2\sigma x_s(n_e\Omega_a/\tau)\tanh(y_0/(2x_s))$, and the normal growth rate $R=hv/y_0$ equals

$$
R=C\,\frac{\sigma^2}{\sigma_1}\tanh\frac{\sigma_1}{\sigma},\qquad C=\frac{h\,n_e\Omega_a}{\tau}>0 .
$$

Consequently $R/(C\sigma^2/\sigma_1)\to 1$ as $\sigma/\sigma_1\to0$ and $R/(C\sigma)\to 1$ as $\sigma/\sigma_1\to\infty$.

## Context

The BCF theory explains why real crystals grow at the low supersaturations where two-dimensional nucleation is negligible, and its parabolic-to-linear crossover is the standard reference law for interpreting growth-rate data in crystallization from vapor and solution.

## Depends on

None.

## Proof depends on

None.

## Expansion

The terrace equation is a linear constant-coefficient boundary-value problem with a unique solution, written explicitly above. The adatom flux into the step at $x=0$ from both adjacent terraces is $2n_eD_s|\psi'(0)|$ with $D_s=x_s^2/\tau$, and $\psi'(0)=-(\sigma/x_s)\tanh(y_0/(2x_s))$, so multiplying by $\Omega_a$ gives the step velocity $v$. Substituting $y_0=2x_s\sigma_1/\sigma$ into $R=hv/y_0$ gives the closed form, and the two limits follow from $\tanh u\to1$ as $u\to\infty$ and $\tanh u/u\to1$ as $u\to0$. The factor $19$ comes from BCF's analysis of a rotating spiral whose curvature at the core equals $1/\rho_c$; the Archimedean approximation gives $4\pi\rho_c$, and the law above uses only that $y_0\propto1/\sigma$. Prerequisites are the derivation of the spiral spacing from curvature-dependent step velocity, the justification of the quasi-static and perfect-sink approximations, and the BCF surface diffusion model itself.

## Sources

- [W. K. Burton, N. Cabrera, F. C. Frank, The growth of crystals and the equilibrium structure of their surfaces, Phil. Trans. R. Soc. A 243 (1951) 299–358](https://doi.org/10.1098/rsta.1951.0006)
