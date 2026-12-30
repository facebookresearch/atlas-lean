# Attraction to the Van der Pol cycle at unit parameter

For the Van der Pol equation $x''-(1-x^2)x'+x=0$, there is a periodic orbit $C$ in the position–velocity plane. Every initial state other than $(0,0)$ gives a forward trajectory approaching this same orbit:

$$\lim_{t\to\infty}\inf_{z\in C}\big\|(x(t),x'(t))-z\big\|=0.$$

The initial state $(0,0)$ instead gives the stationary solution.

## Depends on

- [Van der Pol equation in the phase plane](equation-in-the-phase-plane.md)
- [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md): the statement concerns the trajectory for increasing time from the prescribed state.
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): $C$ is the image of a nonconstant periodic solution, not an equilibrium.

## Proof depends on

- [Poincaré–Bendixson theorem](../../../low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md): a bounded forward orbit whose limit set contains no critical point has a periodic orbit as that limit set. The theorem alone does not identify the same cycle for different initial states.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): boundedness on the maximal forward interval rules out a finite right endpoint for this field on the whole plane.
- [Planar Liénard system with linear restoring term](../../lasalle-s-invariance-principle/dissipation-in-li-nard-systems/planar-lienard-system.md): for $\mu=1$ the Liénard coordinate is $y=x'+f(x)$ with $f(x)=x^3/3-x$.
- [Quadratic energy balance in the Liénard plane](../../lasalle-s-invariance-principle/dissipation-in-li-nard-systems/quadratic-energy-balance.md): use the sign of $-xf(x)$ near zero to control $(x^2+y^2)/2$ when excluding the origin from the limit set.
- [Inner and outer sign conditions](../half-returns-in-an-odd-damping-system/inner-and-outer-sign-conditions.md): Teschl’s conditions (i)–(iii) cover oddness, signs and the lower limit at $+\infty$; (iv) adds monotonicity.
- [Existence of an encircling periodic orbit](../half-returns-in-an-odd-damping-system/existence-of-an-encircling-periodic-orbit.md): conditions (i)–(iii) give a periodic orbit surrounding the origin in the $(x,y)$ plane.
- [Uniqueness and attraction from nonzero states](../half-returns-in-an-odd-damping-system/uniqueness-and-attraction-from-nonzero-states.md): with (iv) as well, this orbit is unique and attracts every trajectory in that plane except the stationary one at the origin.

## Expansion

Justify boundedness for every nonzero initial state, exclusion of the origin from its limit set, and stability of the common cycle asserted for this oscillator after Theorem 8.4.1 in Lebl, §8.4, p. 374.

Verify conditions (i)–(iv) for $f(x)=x^3/3-x$ with $\alpha=\beta=\sqrt{3}$. Justify the correspondence of solutions under $y=x'+f(x)$ and the transfer of convergence to the cycle under the inverse map $(x,y)\mapsto(x,y-f(x))$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.4, Example 8.4.1 and Figure 8.10, p. 373 (the choice $\mu=1$ and the contrast with $\mu=0$); p. 374, opening paragraph (stability of the cycle) and the paragraph applying Theorem 8.4.1 immediately before Example 8.4.2 (all nonzero initial states and the exceptional equilibrium).
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §2.6, Theorem 2.13 and Corollary 2.16, pp. 51–53 (maximal solutions and escape); §7.2, (7.26)–(7.27), the observation after Theorem 7.5 and conditions (i)–(iv), p. 216; Theorem 7.8 (which excepts the origin) and the Van der Pol application following (7.32), p. 219; Problem 7.7, p. 220 (change of coordinates posed as an exercise).
