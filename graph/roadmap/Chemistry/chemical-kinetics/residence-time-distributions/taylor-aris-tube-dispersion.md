# Taylor–Aris dispersion coefficient in a circular tube

Molecular diffusion across a sheared flow makes the long-time axial diffusivity of a passive solute larger than its molecular diffusivity. The correction depends on the square of the **mean** flow velocity.

Consider steady, fully developed Poiseuille flow in a straight circular tube of radius $R>0$, with mean axial velocity $U$, an impermeable wall, no reaction, and constant isotropic molecular diffusivity $D>0$. In the long-time, cross-sectionally averaged Taylor–Aris model, the effective axial diffusion coefficient is

$$
D_{\rm eff}=D+\frac{U^2R^2}{48D}.
$$

Here is the coefficient calculation. Write $\langle f\rangle=(2/R^2)\int_0^R r f(r)\,dr$ and $u(r)=2U(1-r^2/R^2)$. The radial correction $\chi$ solves $-D(r\chi')'=r(u-U)$, with regularity at the axis, zero normal derivative at the wall, and $\langle\chi\rangle=0$. Integrating from the axis gives

$$
\chi'(r)=-\frac{Ur}{2D}\left(1-\frac{r^2}{R^2}\right).
$$

The averaged flux formula gives $D_{\rm eff}-D=\langle(u-U)\chi\rangle=D\langle(\chi')^2\rangle$ by integration by parts. The weighted mean of $r^2(1-r^2/R^2)^2$ is $R^2/12$, giving the factor $1/48$. At $U=0$ only molecular diffusion remains. This is not an exact one-dimensional concentration profile at every time: the reduction describes axial spreading after transverse diffusion has sampled the section, on times long compared with $R^2/D$ and away from tube-end effects.

## Expansion

Statement prerequisites:

- [Pipe Poiseuille velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-poiseuille-velocity.md)
- [Mean pipe velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-mean-velocity-eq.md)

Proof prerequisites:

- [Pipe Poiseuille velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-poiseuille-velocity.md) and [mean pipe velocity](../../../Physics/fluid-mechanics/pipe-and-channel-flow/laminar-flow-ports/pipe-mean-velocity-eq.md), for the zero-mean shear in the radial equation.

## Sources

- R. Aris, [On the dispersion of a solute in a fluid flowing through a tube](https://doi.org/10.1098/rspa.1956.0065), *Proceedings of the Royal Society A* 235 (1956), 67–77.
- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 18, Models for Nonideal Reactors](https://websites.umich.edu/~elements/5e/18chap/Fogler_Web_Ch18.pdf), §18.4.4, Eq. (18-33), for the axial molecular term plus the shear correction.
