# Standing waves in a rectangular tank

Let $L,B,H>0$ be the length, width and depth of a rectangular tank at rest and
let $g>0$ denote gravitational acceleration. Use the linearised gravity-wave
problem in the box $0<x<L$, $0<y<B$, $-H<z<0$, with its flat-bed and
free-surface conditions. The side walls require the velocity potential $\phi$
to obey $\phi_x=0$ at $x=0,L$ and $\phi_y=0$ at $y=0,B$. Require $\phi$ to be
spatially $C^2$ inside the box and jointly $C^1$ in $(x,y,z,t)$ on its
closure, and the elevation $\eta$ to be $C^1$ in $(x,y,t)$ up to the edges.
Use interior traces for derivatives on every face, including the walls.

For integers $n,m\ge0$ not both zero, define the horizontal profile $F$,
wavenumber $k$ and angular frequency $\omega$ by

$$
F(x,y)=\cos\left(\frac{n\pi x}{L}\right)\cos\left(\frac{m\pi y}{B}\right),
\qquad k=\pi\sqrt{\frac{n^2}{L^2}+\frac{m^2}{B^2}},
\qquad \omega=\sqrt{gk\tanh(kH)}.
$$

For each real $a\ne0$ the following elevation and potential give a classical
standing-wave solution for all times $t\in\mathbb R$:

$$
\begin{aligned}
\eta(x,y,t)&=a F(x,y)\cos(\omega t),\\
\phi(x,y,z,t)&=-\frac{ga}{\omega}\frac{\cosh(k(z+H))}{\cosh(kH)}
 F(x,y)\sin(\omega t).
\end{aligned}
$$

The longitudinal sloshing modes have $m=0$, so $k=n\pi/L$ with $n=1,2,\ldots$.

## Depends on

- [Linearised water-wave problem over a flat bed](linearised-water-wave-problem.md)

## Proof depends on

None.

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb),
  6th ed. (1932), Dover printing (1945), Art. 257, (1)–(5), p. 440 and the
  first paragraph on p. 441, applying Art. 190, (1)–(4), p. 284, to the
  horizontal profiles. Art. 228, (4)–(8), pp. 364–365 and the end-wall
  condition on p. 366 give the longitudinal case. Here the time phase in
  Art. 228 is $\pi/2$, the potential has reversed sign, and $L,B$ replace
  the side lengths $a,b$ of Art. 190. The classical trace convention here
  extends the flat-bed definition to the sides of the tank.
