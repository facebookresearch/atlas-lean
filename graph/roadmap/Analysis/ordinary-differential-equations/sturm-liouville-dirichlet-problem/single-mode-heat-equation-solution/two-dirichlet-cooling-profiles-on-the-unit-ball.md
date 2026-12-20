# Radial Dirichlet heat-mode amplitudes for two initial temperatures in the unit ball

Let $B$ be the open unit ball in $\mathbb R^3$, let $r=|x|$, and let $g$ be one of the initial temperatures $g(r)=\cos(\pi r)$ and $g(r)=1-r$. Consider solutions $u(x,t)$ of $u_t=\Delta u$ in $B\times(0,\infty)$ that are smooth up to the wall for positive time: all partial derivatives of $u$ in $(x,t)$, of every order, exist and are continuous on $B\times(0,\infty)$ and extend continuously to $\overline B\times(0,\infty)$, so up to the wall $\partial B$. Require zero boundary temperature, $u=0$ on $\partial B\times(0,\infty)$ for this extension, and initial trace $g$ in $L^2(B)$: $\int_B|u(x,t)-g(|x|)|^2\,dx\to0$ as $t\to0^+$. In each case exactly one such solution exists; it is radial (it depends on $x$ only through $r$) and is given by

$$u(x,t)=\sum_{n=1}^\infty b_n\,e^{-(n\pi)^2t}\,\frac{\sin(n\pi r)}{r},\qquad t>0,$$

where the radial factor at $r=0$ means $n\pi$. The amplitudes are

- For $g(r)=\cos(\pi r)$, $b_1=-1/(2\pi)$ and $b_n=2n(-1)^n/[\pi(n^2-1)]$ for $n\ge2$.
- For $g(r)=1-r$, $b_n=4(1-(-1)^n)/(n\pi)^3$ for $n\ge1$.

The cosine datum does not vanish at the wall. In that case the solution is not asserted to be continuous at $r=1,t=0$.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)

## Proof depends on

- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md)
- [The sine Hilbert basis of $L^2([0, 1])$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Time derivative of a single heat mode](heat-mode-has-deriv-at-t.md)

## Expansion

A good expansion links:

- The amplitude integrals $b_n=2\int_0^1r\,g(r)\sin(n\pi r)\,dr$ for the two data.
- Radial modes: $\sin(k|x|)/|x|$ extends smoothly to $\mathbb R^3$ and satisfies $\Delta\varphi=-k^2\varphi$.
- Termwise differentiation of a series of functions whose termwise derivatives converge locally uniformly.
- Integration of radial functions over the ball in spherical coordinates: $\int_B|f(|x|)|^2\,dx=4\pi\int_0^1|f(r)|^2r^2\,dr$.
- Parseval's identity for the sine basis of $L^2(0,1)$.
- Energy decay: for a solution vanishing on the wall, $\int_Bw(x,t)^2\,dx$ is nonincreasing in $t$, which gives uniqueness.
- [Differentiation under the integral sign](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/README.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=290), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8, Problem 4(c)–(d), printed pp. 279–280, for the setting: the heat problem in the unit ball of $\mathbb R^3$ with the initial temperatures $\cos(\pi r)$ and $1-r$, posed there as an exercise. The main result is derived here.
