# Tangent turning number of an immersed loop

Let $c:[a,b]\to\mathbb R^2$ be $C^2$ with $a<b$, nowhere-zero velocity, $c(a)=c(b)$ and $c'(a)=c'(b)$ (one-sided derivatives at the endpoints). Its velocity travels around a closed path in the punctured plane. Counting turns of **that path** about zero measures rotation of the tangent, even when $c$ crosses itself. It requires neither a point inside $c$ nor a choice of positive orientation for the traversal. The plane has its usual counterclockwise orientation.

## Depends on

- [Signed bending at arbitrary speed](bending-at-arbitrary-speed.md)
- [Oriented planar determinant](det2.md)

## The velocity path

Use the ordinary [winding of a closed complex path](https://github.com/facebookresearch/atlas-lean/blob/23beee75d2793dfdd5dcd2abd4d1efca1ed448ba/MathlibExt/Analysis/Complex/WindingNumber.lean#L26-L38) about zero, identifying the oriented plane with $\mathbb C$. The angle lift for a path avoiding zero (Sjamaar, Theorem 4.13 below) applies to $c'$, not to $c$. Normalisation does not change the angle. In coordinates the angle form is $(x\,dy-y\,dx)/(x^2+y^2)$; its pullback along $c'$ gives the time turning rate. Integrating that rate gives the change of the lifted angle by the [fundamental theorem of calculus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1137-L1144).

## Expansion

- Define the tangent turning number $n(c)$ as the winding of the velocity loop about zero: for a continuous angle $\theta$ of $c'/\lVert c'\rVert$, it is $(\theta(b)-\theta(a))/(2\pi)$.
- The endpoint quotient is an integer independent of the lift: matched velocities give identical endpoint directions, and two lifts on the interval differ by a constant in $2\pi\mathbb Z$.
- For increasing $t$, the integral formula is $2\pi n(c)=\int_a^b \det(c'(t),c''(t))/\lVert c'(t)\rVert^2\,dt=\int_a^b k(t)\lVert c'(t)\rVert\,dt$. Pulling back the angle form uses squared speed, not cubed speed, in the time integral.
- Reversing the traversal negates $n(c)$: an angle for the reversed tangent at $t$ is $\theta(a+b-t)+\pi$, whose endpoint difference has the opposite sign.
- The immersed figure eight $c(t)=(\sin t,\sin 2t)$, $0\le t\le2\pi$, has $n(c)=0$. Its velocity $(\cos t,2\cos 2t)$ never vanishes and takes the same value at $t$ and $2\pi-t$: the second half retraces the first velocity path backwards. By contrast, in Paulin’s double curl (Fig. 38, $\gamma_2$), the tangent points right twice, once at the bottom of each curl. At both visits it turns from downward-right to upward-right, so each contributes $+1$ to the degree of the unit tangent and $n(\gamma_2)=+2$. The drawing has a transverse crossing: it is not a circle traversed twice, though a counterclockwise circle traversed twice has the same turning number. This count uses tangent directions, not winding of positions about a point.
- For $c(t)=(2+\cos t,\sin t)$ on $[0,2\pi]$, $n(c)=1$ since the tangent has angle $t+\pi/2$. The position has winding zero about the origin: it stays in the right half-plane, where a single-valued angle returns to its starting value.

For a positively oriented simple unit-speed curve with the specified period and a supplied differentiable tangent angle, [Hopf’s Umlaufsatz](hopf-umlaufsatz.md) identifies the total as $+2\pi$. Integrality for immersed loops alone does not fix this value.

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*, M1 2025–26, CC2 2026, Exercise 3(1), Fig. 38, p. 469](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=469). The drawing specifies the traversal; the signed tangent count above gives the answer for the double curl.

- Reyer Sjamaar, [*Manifolds and Differential Forms*, revised 2017, Ch. 4, Exercise 4.14(i–iii), pp. 60–61](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=66), for turning of the derived path, reversal and comparison with position winding. [Theorem 4.13 and Corollary 4.14, pp. 56–57](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=62) give the angle-form calculation along a nonvanishing path. For a $C^1$ velocity the same calculation uses only its first derivative.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry? Curves and surfaces*, v7, §6C, pp. 57–59](https://arxiv.org/pdf/2012.11814v7#page=57), for the unit-speed angle increment, its simple-curve specialisation and examples of other signed totals (Exercise 6.6).
