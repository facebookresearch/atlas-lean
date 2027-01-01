# Exterior radial coefficient from spherical flux

**Lemma (Ivrii, §7.3.1, flux calculation preceding (7.3.2), p. 259).** Let $n\ge3$ and $R>0$. Let $f$ be a radial volume density supported in the closed ball of radius $R$ in $\mathbb R^n$, and let $u(x)=U(|x|)$ be its Newtonian volume potential with the sign convention $\Delta u=f$. Write $U(r)=Ar^{2-n}+B$ for $r>R$. If $M=\int_{\mathbb R^n}f(x)\,dx$ is the full volume mass and $\sigma_n$ is the area of the unit sphere in $\mathbb R^n$, then

$$M=-(n-2)\sigma_n A.$$

On a sphere of radius $\rho>R$, the outward normal derivative is the constant $U'(\rho)=-(n-2)A\rho^{1-n}$. Multiplying by the sphere area $\sigma_n\rho^{n-1}$ gives the outward flux $-(n-2)\sigma_n A$. Gauss’s formula (7.2.2) equates this flux with the integral of $\Delta u=f$ over the enclosed ball, which contains the entire source. The minus sign in Ivrii’s version of (7.2.2) accounts for the use of the inward normal there.

## Depends on

- [Newtonian volume potential of a radial source](newtonian-volume-potential-of-a-radial-source.md)

## Proof depends on

- [Radial harmonic profile of an exterior volume potential](radial-harmonic-profile-of-an-exterior-volume-potential.md): supplies the exterior power law used in the normal derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=269), University of Toronto APM346, snapshot of 7 June 2021, §7.3.1, p. 259, spherical flux calculation and (7.3.2); [§7.2.1](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=261), pp. 251–252, Remark 7.2.1, (7.2.2), and the sphere area formula.
