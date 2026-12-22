# Flux and heat storage in a two-material rod

A rod of length $L>0$ and unit cross-section has both ends held at temperature zero and generates one unit of heat per unit length per unit time. Its thermal **resistivity** (the reciprocal of conductivity) is $\rho(x)=\rho_0+\Delta\mathbf1_E(x)$, where $0<\rho_0<\rho_1$, $\Delta=\rho_1-\rho_0$ and the measurable high-resistance phase $E\subset[0,L]$ has prescribed length $0<s<L$. Write $h=L-s$ and $R=\rho_0 L+\Delta s$. The steady temperature satisfies

$$-(\rho^{-1}u')'=1,\qquad u(0)=u(L)=0.$$

Record the **outward** heat flux $m$ at the left end and the total integrated temperature $Q=\int_0^L u(x)\,dx$. With unit volumetric heat capacity, $Q$ is the stored heat relative to the boundary temperature. The right outward flux is $L-m$. Labels distinguish the two ends.

**Attainable pairs.** For proposed $m$ put

$$c=\frac{Rm-\rho_0L^2/2}{\Delta s},\qquad \bar c=\frac{L^2/2-sc}{h},\qquad V(m)=\frac{m^3+(L-m)^3}{3}.$$

The pair $(m,Q)$ occurs if and only if $s/2\le c\le L-s/2$ and $Q_-\le Q\le Q_+$, where

$$Q_-=\rho_0 V(m)+\Delta\left[s(c-m)^2+\frac{s^3}{12}\right],\qquad Q_+=\rho_1 V(m)-\Delta\left[h(\bar c-m)^2+\frac{h^3}{12}\right].$$

Here $c$ and $\bar c$ are the respective phase centroids; neither is generally the midpoint of the rod. Write $I(z,k)=[z-k/2,z+k/2]$. At fixed flux the only minimizing design, up to null sets, is $E_-=I(c,s)$. The only maximizing design is $E_+=[0,L]\setminus I(\bar c,h)$. **Every intermediate pair** is realized with the high-resistance phase occupying at most two intervals. At either extreme admissible flux the two designs coincide and there is only one admissible $Q$.

The sharp deficit estimates at fixed flux are

$$ Q-Q_-\ \ge\ \frac{\Delta s}{8}|E\mathbin\triangle E_-|^2,\qquad Q_+-Q\ \ge\ \frac{\Delta h}{8}|E\mathbin\triangle E_+|^2,$$

where $|\cdot|$ denotes length and $\triangle$ is symmetric difference. At every strictly interior admissible flux, the constants in both bounds are attained by nontrivial, arbitrarily small exchanges of material (separate designs for the two bounds).

## Depends on

- [Weak solution of a divergence-form elliptic equation](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md): the forcing is uniform, and the weak Dirichlet equation is $\int_0^L\rho^{-1}u'\varphi'\,dx=\int_0^L\varphi\,dx$. No derivative of the material coefficient or finite-interface assumption is made.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): rescale the unit interval to $(0,L)$. An $H^1$ function has a representative equal to a constant plus the integral of its weak derivative, and it belongs to $H^1_0$ exactly when both endpoint values vanish. This applies to the temperature and tests, and the $H^1$ characterization applies to the flux once its distributional derivative is known. The boundary temperatures are prescribed, not the flux.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Oriented integral balance law](has-deriv-at-integral-of-local-conservat.md)
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

A good expansion links pages for:

- The resistivity moments $\int_0^L x\rho(x)\,dx$ and $\int_0^L (x-m)^2\rho(x)\,dx$ for the boundary fluxes and the stored heat.
- The shell inequality for extremal arrangements at a fixed centroid.
- Two-interval arrangements realising intermediate stored heat at the same centroid.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for the conductive flux proportional to the negative temperature gradient and the source-free heat balance. The main result is derived here.
