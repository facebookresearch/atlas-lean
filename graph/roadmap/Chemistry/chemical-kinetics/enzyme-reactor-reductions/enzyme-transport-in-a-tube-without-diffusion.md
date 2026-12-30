# Enzyme transport in a tube without diffusion

Consider the reaction $S+E\rightleftharpoons C\to E+P$ in a semi-infinite tube with Poiseuille flow. Let $k_1,k_{-1},k_2>0$ be the binding, dissociation and product formation rates. Use positive inlet scales $S_0$ for substrate and $E_0$ for total enzyme. Write $s,p$ for substrate and product concentrations divided by $S_0$, and $c$ for complex concentration divided by $E_0$.

Use dimensionless time $t$ in units of $1/(k_1 E_0)$, axial distance $x$ in units of the centerline speed times this time unit, and radius $r$ in units of the tube radius. At fixed $0\le r<1$ put $y=x/(1-r^2)$ and $D=\partial_t+\partial_y$. Set

$$
\varepsilon=\frac{E_0}{S_0},\qquad K_s=\frac{k_{-1}+k_2}{k_1S_0},\qquad
L_s=\frac{k_{-1}}{k_1 S_0},\qquad \mu=K_s-L_s.
$$

With diffusion omitted, impose the following equations separately on the open regions $0<y<t$ and $0<t<y$. No classical derivatives are required on the front $y=t$.

$$
\varepsilon Dc=s(1-c)-K_s c,\qquad Ds=L_s c-s(1-c),\qquad Dp=\mu c.
$$

Initially $s=c=p=0$ for $y>0$. At the inlet $y=0$, prescribe $s=f(t)$ and $c=p=0$ for $t>0$, with $f$ the nonnegative scaled substrate feed.

## Depends on

- [Pipe Poiseuille velocity](../../../Physics/fluid-mechanics/laminar-flow-ports/pipe-poiseuille-velocity.md): use the axial velocity relative to its centerline value.
- [Mass-action rate of the substrate](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/substrate-rate.md)
- [Mass-action rate of the enzyme–substrate complex](../../../Biology/systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/complex-rate.md)
- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

None.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=1), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §1, (1), p. 289; §2, pp. 289–291, especially (6a), (8), (10), (14) and (16); §3, p. 292, (17)–(22).
