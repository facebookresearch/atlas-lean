# Mixed return-displacement derivative at a Melnikov zero

Let $a$ lie in a period annulus of $\dot x=f(x)$, and let $M$ and $\Delta$ be the Melnikov integral and normal return displacement for the autonomous perturbation $\dot x=f(x)+\varepsilon g(x,\varepsilon)$. Assume $f$ is $C^2$ in $x$ and $g$ is jointly $C^2$ in $(x,\varepsilon)$ near the orbit at $\varepsilon=0$. In the section coordinate $x=a+v n$, where $n=Jf(a)$ is the positive quarter turn of $f(a)$, suppose $M(a)=0$. Then

$$
\partial_\varepsilon\partial_v\Delta(0,0)=\|n\|^2\,DM(a)[n].
$$

Here $DM(a)[n]$ is the derivative in the direction $n$, without normalization.

## Depends on

- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Melnikov integral for an autonomous planar perturbation](melnikov-integral-for-an-autonomous-planar-perturbation.md)
- [Normal displacement after one return](normal-displacement-after-one-return.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Coordinate Derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [First variation of the normal return displacement](first-variation-of-normal-return-displacement.md)

## Expansion

- Set $x_v=a+vn$ and let $A(v)$ denote the derivative at $\varepsilon=0$ of $\Phi_\varepsilon(\tau(v,\varepsilon),x_v)-x_v$. Decompose $A(v)=c(v)f(x_v)+M(x_v)Jf(x_v)$ using the first variation at $x_v$: the variation of the return time contributes only along $f(x_v)$, and the transverse inner product is $\|f(x_v)\|^2 M(x_v)$, not the coefficient $c(v)$ (compare Teschl, §12.4, (12.56) and (12.59), p. 326).
- Prove that for $f$ and $g$ of class $C^2$ the function $c$ of the previous step is continuous at $0$ (not covered in Teschl, 2012, §12.4, p. 326).
- Derive $c(0)=0$ locally: the return displacement lies along the fixed section direction $n$, hence $\langle A(0),f(a)\rangle=0$. Since $Jf(a)\perp f(a)$, this gives $c(0)\|f(a)\|^2=0$ and $f(a)\ne0$. This is a projection argument, not a quotation of (12.62).
- Prove that for $f$ and $g$ of class $C^2$, $\Delta$ is $C^2$ near $(0,0)$ and $\partial_\varepsilon\partial_v\Delta(0,0)=\partial_v\partial_\varepsilon\Delta(0,0)$ (not covered in Teschl, 2012, §12.4, (12.63), p. 327).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=338), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4, pp. 326–327, (12.59)–(12.63), especially (12.63).
- Read in the author-hosted preliminary version of Teschl's book (PDF created 2012, revised 2013; SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e); step locators follow its printed page numbers.
