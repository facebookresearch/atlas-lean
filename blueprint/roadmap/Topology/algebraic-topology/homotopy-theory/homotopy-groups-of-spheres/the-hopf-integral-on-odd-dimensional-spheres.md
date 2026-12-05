# A primitive detects the Hopf map

The Hopf map $h:S^3\to S^2$ and a constant map both induce zero in degree-two cohomology: there is no degree-two class on $S^3$ to receive the area class. But the two maps are not homotopic. The distinction can be read from a primitive of the pulled-back area form, even though the primitive itself is not unique.

Let $n>1$ and $f:S^{2n-1}\to S^n$ be smooth. Use real differential forms and orient both spheres. Choose a smooth $n$-form $\omega$ with integral one on the target. Its pullback is closed, and $H^n_{\mathrm{dR}}(S^{2n-1})=0$, so there is an $(n-1)$-form $\beta$ with $d\beta=f^*\omega$. The **Hopf integral** is

$$
H(f)=\int_{S^{2n-1}}\beta\wedge d\beta .
$$

This is a secondary invariant: the first class vanishes, and it is the choice of a primitive for a representative of that zero class that makes a new test possible. This is not the mapping degree of $f$; the source and target have different dimensions.

## Why the choices disappear

Another primitive is $\beta+d\lambda$, since $H^{n-1}_{\mathrm{dR}}(S^{2n-1})=0$. The change of integrand is $d(\lambda\wedge d\beta)$, with integral zero on the closed source. Another normalised top form is $\omega+d\eta$, since integration identifies $H^n_{\mathrm{dR}}(S^n)$ with $\mathbb R$. Put $a=f^*\eta$ and take $\beta+a$ as the new primitive. Two of the extra terms, $a\wedge d\beta$ and $a\wedge da$, vanish pointwise: they come from forms of degree $2n-1>n$ on the target. For the third, $d\beta\wedge a=0$ for the same reason, so $\beta\wedge da=(-1)^{n-1}d(\beta\wedge a)$ has integral zero by Stokes.

For a smooth homotopy $F:[0,1]\times S^{2n-1}\to S^n$, the cylinder retracts onto the sphere, so $F^*\omega=dB$ there. Now

$$
d(B\wedge dB)=F^*(\omega\wedge\omega)=0.
$$

Give the cylinder the time-first orientation. Stokes subtracts the integral at time zero from that at time one; the restrictions of $B$ are permissible endpoint primitives. Thus $H$ is unchanged. A continuous homotopy between smooth maps can likewise be smoothed relative to its endpoints. For a constant map take $\beta=0$. If $n$ is odd, $\beta$ has even degree, so $2\beta\wedge d\beta=d(\beta\wedge\beta)$ and the integral is always zero. There is no analogous cancellation for $n=2$.

## The sign and the normalisation on the Hopf fibration

Use $S^3=\partial B^4\subset\mathbb C^2$ with its outward-first boundary orientation and $\mathbb{CP}^1$ with its complex orientation. For $z=x_1+iy_1$, $w=x_2+iy_2$, the map is $h(z,w)=[z:w]$. On the whole ball set

$$
L=\frac{1}{2\pi}\sum_{j=1}^2(x_j\,dy_j-y_j\,dx_j),\qquad \beta=L|_{S^3}.
$$

To see which area form this normalises, write $u=z/w=a+ib$. The local section $s(u)=(u,1)/\sqrt{1+|u|^2}$ has $s^*\beta=(a\,db-b\,da)/(2\pi(1+|u|^2))$. Writing a point as $e^{i\theta}s(u)$ adds only $d\theta/(2\pi)$ to this expression. Hence $d\beta=h^*\omega$, where

$$
\omega=\frac{da\wedge db}{\pi(1+|u|^2)^2}.
$$

In the reciprocal coordinate $1/u$ this has the same expression, so it extends across infinity. Integrating in polar coordinates gives $2\int_0^\infty r(1+r^2)^{-2}\,dr=1$. Now apply Stokes on the **ball**, where $dL$ is especially simple:

$$
H(h)=\int_{B^4}dL\wedge dL
=\frac{2}{\pi^2}\int_{B^4} dx_1\wedge dy_1\wedge dx_2\wedge dy_2=1,
$$

since the unit four-ball has volume $\pi^2/2$. Reversing the source orientation reverses this answer. Reversing the target orientation does not: both the normalised form and its chosen primitive can then be negated. No count of regular values, classification of homotopy groups of spheres, or general integrality theorem is used in this calculation.

## Proof depends on

- [Stokes for a smooth manifold with boundary](../../../../Geometry/differential-topology/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [Integration of a top class on an oriented manifold](../../../../Geometry/differential-topology/compactly-supported-forms-and-duality/finite-cover-wedge-duality.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS 2006–2007, E.158, p. 283; indications for (1)–(3), pp. 298–299. The problem asks for the constant map and $[z:w]$ in (4); the normalised ball calculation above supplies that step. See also Th. 6.16, p. 235 (smoothing homotopies, referred to Godbillon), Prop. 6.24, pp. 240–241 (sphere cohomology), Th. 6.40, pp. 257–258 (Stokes), and Cor. 6.54, p. 268 (top-degree integration).
- J. H. C. Whitehead, [*An expression of Hopf’s invariant as an integral*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/hopf10.pdf), PNAS 33 (1947), pp. 117–118, eqs. (1.1)–(1.4): the classical identification for $S^3\to S^2$, with unit-integral area form. That identification is not needed for the homotopy and choice-independence arguments above.
