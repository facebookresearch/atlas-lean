# Mott–Schottky Space-Charge Capacitance–Voltage Relation

For a uniformly doped n-type semiconductor electrode in depletion, the exact one-dimensional Poisson–Boltzmann solution gives a space-charge capacitance whose inverse square is affine in the applied potential up to exponentially small terms, with slope fixed by the donor density and intercept by the flat-band potential.

Let a semiconductor with absolute permittivity $\varepsilon>0$ and fully ionized donor density $N_D>0$ occupy $x>0$, with electron density in Boltzmann equilibrium and holes, surface states and the Helmholtz-layer drop neglected (all applied potential drops in the space-charge region). Let $U$ be the electrode potential, $U_{fb}$ the flat-band potential, $Y=e(U-U_{fb})/(k_BT)$, and $L_D=\sqrt{\varepsilon k_BT/(e^2N_D)}$. The dimensionless band bending $y(x)$ solves

$$
L_D^2\,y''=1-e^{-y}\quad(x>0),\qquad y(0)=Y,\qquad y(x)\to0,\ y'(x)\to0\ (x\to\infty).
$$

For each $Y>0$ (depletion) there is a unique solution, the space charge per unit area is $Q(Y)=\frac{\varepsilon k_BT}{eL_D}\sqrt{2(Y+e^{-Y}-1)}$, and the differential capacitance per unit area $C_{sc}=dQ/dU$ is

$$
C_{sc}=\frac{\varepsilon}{L_D}\,\frac{1-e^{-Y}}{\sqrt{2(Y+e^{-Y}-1)}}.
$$

Consequently, for an electrode of area $A>0$ with capacitance $AC_{sc}$,

$$
\frac{1}{(AC_{sc})^2}=\frac{2}{\varepsilon eN_DA^2}\left(U-U_{fb}-\frac{k_BT}{e}\right)+\frac{2L_D^2}{\varepsilon^2A^2}\,O\!\left(Ye^{-Y}\right)\qquad(Y\to\infty).
$$

The effective depletion width $W=\varepsilon/C_{sc}$ satisfies $W^2=\frac{2\varepsilon}{eN_D}\left(U-U_{fb}-\frac{k_BT}{e}\right)+L_D^2\,O(Ye^{-Y})$.

## Context

The Mott–Schottky relation is the standard method for determining donor densities and flat-band potentials of semiconductor electrodes and Schottky contacts from capacitance–voltage data.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplying the ODE by $y'$ and integrating from $x$ to infinity gives $L_D^2(y')^2=2(y+e^{-y}-1)$; since $y+e^{-y}-1>0$ for $y\ne0$, the decaying branch $y'=-L_D^{-1}\sqrt{2(y+e^{-y}-1)}$ gives existence and uniqueness by separation of variables. Gauss's law gives $Q=\varepsilon(k_BT/e)|y'(0)|$, and differentiating in $U$ (with $dY/dU=e/k_BT$) yields $C_{sc}$. Then $1/C_{sc}^2=(L_D^2/\varepsilon^2)\,g(Y)$ with $g(Y)=2(Y+e^{-Y}-1)/(1-e^{-Y})^2$, and expanding $(1-e^{-Y})^{-2}=1+2e^{-Y}+O(e^{-2Y})$ gives $g(Y)=2(Y-1)+(4Y-2)e^{-Y}+O(Ye^{-2Y})$; since $L_D^2(Y-1)=\frac{\varepsilon}{eN_D}\left(U-U_{fb}-\frac{k_BT}{e}\right)$, this gives the affine law. Key sub-lemmas: the phase-plane argument for the decaying solution and the elementary asymptotic estimate of $g$; the physical reduction (fixed Helmholtz drop, no surface states, Boltzmann statistics) is the modeling hypothesis.

## Sources

- [W. Schottky, Zur Halbleitertheorie der Sperrschicht- und Spitzengleichrichter, Z. Phys. 113 (1939) 367–414](https://doi.org/10.1007/BF01340116)
- [N. F. Mott, The theory of crystal rectifiers, Proc. R. Soc. Lond. A 171 (1939) 27–38](https://doi.org/10.1098/rspa.1939.0051)
