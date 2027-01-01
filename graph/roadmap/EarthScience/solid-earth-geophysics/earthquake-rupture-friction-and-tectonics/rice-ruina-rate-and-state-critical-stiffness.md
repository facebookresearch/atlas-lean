# Rice–Ruina critical stiffness for rate-and-state friction

The linear stability of steady sliding depends on the stiffness of the loading spring. Both choices of the state law below give the same threshold.

Let the normal stress $\sigma$, driving speed $V_0$, characteristic slip distance $D_c$ and friction parameters $a,b$ be positive, and let $\mu_0\in\mathbb R$. Write $\delta$ for slip, $V$ for slip rate and $\theta$ for the state variable. Use the friction coefficient

$$\mu_f(V,\theta)=\mu_0+a\ln\frac{V}{V_0}+b\ln\frac{V_0\theta}{D_c}.$$

With $u=V\theta/D_c$, choose either $g(V,\theta)=1-u$ (aging law) or $g(V,\theta)=-u\ln u$ (slip law) for the state rate. To define the fields on all real inputs, division by zero and $\ln 0$ give zero, and $\ln x=\ln|x|$ for $x<0$.

For each spring stiffness $k>0$, the two systems and their equilibria are as follows:

- For mass $m>0$, in coordinates $X=(x,V,\theta)$ with $x=\delta-V_0t$ at time $t$, the inertial system has equilibrium $(-\sigma\mu_0/k,V_0,D_c/V_0)$ and vector field

    $$\dot X=\left(V-V_0,\frac{-kx-\sigma\mu_f(V,\theta)}{m},g(V,\theta)\right).$$

- For $m=0$, in coordinates $Y=(V,\theta)$, the quasi-static system has equilibrium $(V_0,D_c/V_0)$ and vector field

    $$\dot Y=\left(\frac Va\left(\frac k\sigma(V_0-V)-\frac{b\,g(V,\theta)}{\theta}\right),g(V,\theta)\right).$$

Let $J_m(k)$ be the Jacobian of the corresponding field at its equilibrium. Its eigenvalues are the complex numbers $s$ with $\det(J_m(k)-sI)=0$. Linear stability means that all eigenvalues have negative real part; linear instability means that some eigenvalue has positive real part. Put $\mathcal M=mV_0^2/(\sigma D_c)$.

1. If $a\ge b$, then $J_m(k)$ is linearly stable for every $m\ge0$ and $k>0$.

2. If $b>a$, then $J_m(k)$ is linearly stable for $k>k_c$ and linearly unstable for $0<k<k_c$, where

    $$k_c=\frac{\sigma(b-a)}{D_c}\left(1+\frac{\mathcal M}{a}\right)\quad(m>0),\qquad k_c=\frac{\sigma(b-a)}{D_c}\quad(m=0).$$

3. If $b>a$, then $J_m(k_c)$ has the eigenvalues $\pm i\omega_c$, where

    $$\omega_c=\frac{V_0}{D_c}\sqrt{\frac{k_cD_c/\sigma}{\mathcal M+a}}\quad(m>0),\qquad \omega_c=\frac{V_0}{D_c}\sqrt{\frac{b-a}{a}}\quad(m=0).$$

    For $m>0$, every other eigenvalue is real and negative.

## Remarks

The source's claims beyond the statement above.

The interpretation of the threshold as a Hopf bifurcation leading to stick-slip below $k_c$ goes beyond the linear stability statement. It is attributed to the account of Rice and Ruina in C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed. (2002), Chapter 2, pp. 53–100 (not read; unverified).

## Depends on

None.

## Proof depends on

None.

## Sources

- J. H. Dieterich, Modeling of rock friction 1. Experimental results and constitutive equations, *Journal of Geophysical Research* 84(B5) (1979), pp. 2161–2168, [DOI:10.1029/jb084ib05p02161](https://doi.org/10.1029/jb084ib05p02161), credited for the rate- and state-dependent friction law in the setup, as presented in C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock friction), pp. 53–100 (not read; unverified).
- A. Ruina, Slip instability and state variable friction laws, *Journal of Geophysical Research* 88(B12) (1983), pp. 10359–10370, [DOI:10.1029/jb088ib12p10359](https://doi.org/10.1029/jb088ib12p10359), credited for the aging and slip laws in the setup and for items 1 and 2 in the quasi-static case $m=0$, as presented in C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock friction), pp. 53–100 (not read; unverified).
- J. R. Rice and A. L. Ruina, Stability of steady frictional slipping, *Journal of Applied Mechanics* 50 (1983), pp. 343–349, [DOI:10.1115/1.3167042](https://doi.org/10.1115/1.3167042), credited for items 1 to 3, as presented in C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 2 (Rock friction), pp. 53–100 (not read; unverified).
