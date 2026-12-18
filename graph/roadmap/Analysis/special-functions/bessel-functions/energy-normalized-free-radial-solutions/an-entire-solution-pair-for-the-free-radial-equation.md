# An entire solution pair for the free radial equation

Fix an integer $\ell\ge0$. For $w\ne0$ write $D_w=w^{-1}d/dw$ and use the spherical Bessel and Neumann functions in the normalization $j_\ell(w)=(-w)^\ell D_w^\ell(\sin(w)/w)$ and $y_\ell(w)=-(-w)^\ell D_w^\ell(\cos(w)/w)$. For $r>0$ and $k^2=z\ne0$ put

$$F_\ell(z,r)=k^{-\ell}r j_\ell(kr),\qquad G_\ell(z,r)=k^{\ell+1}r y_\ell(kr).$$

For each fixed $r>0$ these expressions are single-valued entire functions of $z$ after extension at zero. For every complex energy $z$ the solutions on $r>0$ of

$$-u''(r)+\frac{\ell(\ell+1)}{r^2}u(r)=zu(r)$$

are precisely the linear combinations of $F_\ell(z,\cdot)$ and $G_\ell(z,\cdot)$. No boundary condition at infinity or square integrability of the whole solution pair is imposed.

## Depends on

- [Bessel function of the first kind](../bessel-j.md): on positive arguments the first-kind factor is $j_\ell(w)=\sqrt{\pi/(2w)}\,J_{\ell+1/2}(w)$. The linked cylindrical first-kind series is not a statement about the second-kind solution or its value at zero.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): inserting $u=rh(kr)$ reduces the spatial equation to the spherical Bessel equation in $w=kr$. The displayed differential formulas specify the two classical solutions used in (10.55).
- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): in the sine series for $\sin w/w$, applying $D_w^\ell$ kills the terms of degree below $2\ell$. In the Laurent series for $\cos w/w$ the first power is $w^{-1}$. The factors in $F_\ell,G_\ell$ cancel all remaining powers of $k$ except nonnegative even ones.
- [Locally uniform limits of holomorphic functions are holomorphic](../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): these power series in the energy converge locally uniformly, because at each fixed derivative order only polynomial factors multiply the original factorially decaying coefficients. Thus the formulas extend holomorphically through zero.
- [Global existence and uniqueness for homogeneous linear ODEs](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): the Wronskian stated immediately after (10.56) is one, so the two solutions match arbitrary complex value and derivative at any fixed positive radius. Uniqueness gives the asserted linear combination on $(0,\infty)$. Apply the first-order system to $(u,u')\in\mathbb C^2$ as a real Banach space on compact intervals away from zero, extending its coefficient continuously outside each such interval.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=279), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, (10.54)–(10.56) and the statement of entire dependence immediately after (10.56), p. 267. Both arguments of the Wronskian printed after (10.56) include the spatial prefactor $r$ of (10.55). For the Wronskian convention and initial-value uniqueness see (9.5)–(9.6) and Theorem 9.1, p. 218. The sine/cosine series argument above independently checks the stated entire dependence; at zero energy see the powers in the proof of Theorem 10.9, p. 266.
- Pinned Mathlib gives the [complex cosine and sine series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L70-L79) used in the series check, not the radial solution-pair theorem.
