# Rice–Ruina critical stiffness for rate-and-state friction

Steady sliding of an elastically loaded block with rate-and-state friction is linearly stable exactly when the loading stiffness exceeds an explicit critical value. Below that value stick-slip instability sets in through an oscillatory (Hopf) bifurcation at a known frequency.

A block of mass $m\ge0$ slides with slip $\delta(t)$ and slip rate $V=\dot\delta>0$ under constant normal stress $\sigma>0$. It is driven through a spring of stiffness $k>0$ whose far end moves at constant speed $V_0>0$. The friction coefficient is

$$\mu_f(V,\theta)=\mu_0+a\ln\frac{V}{V_0}+b\ln\frac{V_0\theta}{D_c},\qquad \dot\theta=1-\frac{V\theta}{D_c},$$

with constants $a>0$, $b>0$, $D_c>0$ (the aging law; the slip law $\dot\theta=-(V\theta/D_c)\ln(V\theta/D_c)$ gives the same conclusions). The motion obeys

$$m\,\ddot\delta=k\,(V_0t-\delta)-\sigma\,\mu_f(V,\theta).$$

Steady sliding $V\equiv V_0$, $\theta\equiv D_c/V_0$ is an equilibrium, with steady-state friction $\mu_{ss}(V)=\mu_0+(a-b)\ln(V/V_0)$. Put $\mathcal M=mV_0^2/(\sigma D_c)$.

1. (Velocity strengthening) If $a\ge b$, steady sliding is linearly stable for every $k>0$.

2. (Critical stiffness) If $b>a$, steady sliding is linearly asymptotically stable if $k>k_c$ and linearly unstable if $k<k_c$, where

    $$k_c=\frac{\sigma(b-a)}{D_c}\left(1+\frac{\mathcal M}{a}\right),\qquad k_c=\frac{\sigma(b-a)}{D_c}\quad\text{in the quasi-static case}\quad m=0.$$

3. (Hopf frequency) At $k=k_c$ the linearization has a pair of purely imaginary eigenvalues $\pm i\omega_c$ with

$$\omega_c=\frac{V_0}{D_c}\sqrt{\frac{k_cD_c/\sigma}{\mathcal M+a}},\qquad \omega_c=\frac{V_0}{D_c}\sqrt{\frac{b-a}{a}}\quad\text{when}\quad m=0.$$

In nondimensional form, with $x=V/V_0-1$, $y=V_0\theta/D_c-1$, $\kappa=kD_c/\sigma$ and time measured in units of $D_c/V_0$, the characteristic polynomial of the linearization is $\mathcal Ms^3+(\mathcal M+a)s^2+(\kappa+a-b)s+\kappa$, and the result is its Routh–Hurwitz condition.

A fault patch of size $L$ in an elastic medium of shear modulus $\mu$ has effective stiffness of order $\mu/L$. The criterion therefore implies a minimum nucleation size of order $\mu D_c/(\sigma(b-a))$ for unstable slip.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. H. Dieterich, Modeling of rock friction 1. Experimental results and constitutive equations, Journal of Geophysical Research (1979), pp. 2161-2168, [DOI:10.1029/jb084ib05p02161](https://doi.org/10.1029/jb084ib05p02161).
- A. Ruina, Slip instability and state variable friction laws, Journal of Geophysical Research (1983), pp. 10359-10370, [DOI:10.1029/jb088ib12p10359](https://doi.org/10.1029/jb088ib12p10359).
- J. R. Rice and A. L. Ruina, Stability of steady frictional slipping, Journal of Applied Mechanics (1983), pp. 343-349, [DOI:10.1115/1.3167042](https://doi.org/10.1115/1.3167042).
