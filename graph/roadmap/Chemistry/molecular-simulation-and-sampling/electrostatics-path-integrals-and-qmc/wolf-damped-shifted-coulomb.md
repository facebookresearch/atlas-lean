# Wolf Damped Shifted Pairwise Summation of Coulomb Energies

The Wolf energy, a damped Coulomb sum truncated at $r_c$ with each cutoff sphere charge-neutralized, differs from the Ewald energy by exactly the reciprocal Ewald energy plus an integral of net sphere charges beyond $r_c$. It therefore converges to the Ewald energy only in a joint limit $\alpha\to0$, $r_c\to\infty$.

Let $\Lambda$ be a periodic lattice with cell volume $V>0$, and let charges $q_1,\dots,q_N$ sit at positions $r_1,\dots,r_N$ with $r_i-r_j\notin\Lambda$ for $i\ne j$ and $\sum_iq_i=0$. Fix $\alpha>0$ and $r_c>0$ such that no separation $|r_{ij}+n|$, $(j,n)\ne(i,0)$, equals $r_c$. For each particle $i$ and each $r>0$ let

$$
\Delta q_i(r)=q_i+\sum_{(j,n)\ne(i,0),\ |r_{ij}+n|<r}q_j
$$

be the net charge in the open ball of radius $r$ about $r_i$, counting all periodic images. Define the damped shifted (Wolf) energy

$$
E_{\mathrm{W}}=\frac12\sum_{i=1}^N\sum_{\substack{(j,n)\ne(i,0)\\|r_{ij}+n|<r_c}}q_iq_j\Bigl(\frac{\operatorname{erfc}(\alpha|r_{ij}+n|)}{|r_{ij}+n|}-\frac{\operatorname{erfc}(\alpha r_c)}{r_c}\Bigr)-\Bigl(\frac{\operatorname{erfc}(\alpha r_c)}{2r_c}+\frac{\alpha}{\sqrt{\pi}}\Bigr)\sum_{i=1}^Nq_i^2 .
$$

Let $E_{\mathrm{Ew}}$ be the conducting-boundary Ewald energy with the same $\alpha$, and let $E_{\mathrm{rec}}(\alpha)\ge 0$ be its reciprocal-space part. Put $g(r)=\operatorname{erfc}(\alpha r)/r^2+2\alpha\pi^{-1/2}e^{-\alpha^2r^2}/r$, so that $g=-\frac{d}{dr}\bigl(\operatorname{erfc}(\alpha r)/r\bigr)>0$.

**Theorem.** (a) *Neutralization identity.*

$$
E_{\mathrm{W}}=\frac12\sum_{i=1}^Nq_i\Bigl(\sum_{\substack{(j,n)\ne(i,0)\\|r_{ij}+n|<r_c}}q_j\frac{\operatorname{erfc}(\alpha|r_{ij}+n|)}{|r_{ij}+n|}-\Delta q_i(r_c)\frac{\operatorname{erfc}(\alpha r_c)}{r_c}\Bigr)-\frac{\alpha}{\sqrt{\pi}}\sum_{i=1}^Nq_i^2 ,
$$

so each cutoff sphere is neutralized by the charge $-\Delta q_i(r_c)$ spread on its surface.

(b) *Exact error identity.*

$$
E_{\mathrm{Ew}}-E_{\mathrm{W}}=E_{\mathrm{rec}}(\alpha)+\frac12\sum_{i=1}^Nq_i\int_{r_c}^\infty\Delta q_i(r)\,g(r)\,dr .
$$

(c) *Bound.* If $|\Delta q_i(r)|\le Dr^2$ for all $i$ and all $r\ge r_c$, then

$$
|E_{\mathrm{Ew}}-E_{\mathrm{W}}-E_{\mathrm{rec}}(\alpha)|\le\frac{D\sum_i|q_i|}{2\sqrt{\pi}\,\alpha}e^{-\alpha^2r_c^2}\Bigl(1+\frac{1}{2\alpha^2r_c^2}\Bigr).
$$

Such a constant $D$, depending on the cell and on $\sum_i|q_i|$, exists for every neutral periodic configuration. Hence, for a fixed configuration, $E_{\mathrm{W}}\to E_{\mathrm{Ew}}-E_{\mathrm{rec}}(\alpha)$ as $r_c\to\infty$ with $\alpha$ fixed, and $E_{\mathrm{W}}\to E_{\mathrm{Ew}}$ as $\alpha\to0$ and $r_c\to\infty$ jointly with $\alpha^2r_c^2+\log\alpha\to\infty$.

## Context

Wolf summation and its damped shifted force variant are pairwise, linear-cost alternatives to Ewald sums in condensed phases. The identity shows that their accuracy is controlled by the net charge of large spheres, which is small in screened condensed phases, and it makes explicit that a fixed damping parameter recovers only the real-space part of Ewald.

## Depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Proof depends on

- [Ewald Summation and the de Leeuw-Perram-Smith Surface Term](ewald-summation-boundary-term.md)

## Expansion

Identity (a) is a rearrangement: the shift term summed over pairs inside the sphere, together with the $q_i^2\operatorname{erfc}(\alpha r_c)/(2r_c)$ self term, equals $-\frac12q_i\Delta q_i(r_c)\operatorname{erfc}(\alpha r_c)/r_c$. For (b), the Ewald real-space tail beyond $r_c$ for particle $i$ is a Stieltjes integral $\int_{[r_c,\infty)}\operatorname{erfc}(\alpha r)r^{-1}\,d\Delta q_i(r)$. Integration by parts with the left-continuous function $\Delta q_i$ produces a boundary term $-\Delta q_i(r_c)\operatorname{erfc}(\alpha r_c)/r_c$, which cancels the neutralization term exactly, plus $\int_{r_c}^\infty\Delta q_ig\,dr$. The boundary term at infinity vanishes by the quadratic growth bound. Part (c) bounds $\int_{r_c}^\infty r^2g(r)\,dr$ using Gaussian tail estimates for $\operatorname{erfc}$. Prerequisites: the Ewald decomposition, Stieltjes integration by parts for step functions, the quadratic growth of net charge in balls for neutral periodic configurations, and elementary $\operatorname{erfc}$ tail bounds.

## Sources

- D. Wolf, P. Keblinski, S. R. Phillpot, J. Eggebrecht, Exact method for the simulation of Coulombic systems by spherically truncated, pairwise r^-1 summation, J. Chem. Phys. 110 (1999) 8254-8282. [doi:10.1063/1.478738](https://doi.org/10.1063/1.478738)
- C. J. Fennell, J. D. Gezelter, Is the Ewald summation still necessary? Pairwise alternatives to the accepted standard for long-range electrostatics, J. Chem. Phys. 124 (2006) 234104. [doi:10.1063/1.2206581](https://doi.org/10.1063/1.2206581)
