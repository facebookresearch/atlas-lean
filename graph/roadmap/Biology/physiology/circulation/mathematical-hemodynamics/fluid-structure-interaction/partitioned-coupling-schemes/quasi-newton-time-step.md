# Reduced-model quasi-Newton iteration for implicit fluid–structure coupling

Consider a viscous incompressible fluid in a moving region $\Omega_F(t)$ in arbitrary Lagrangian–Eulerian coordinates and a hyperelastic structure in Lagrangian coordinates. The interface is $\Sigma(t)$, its reference configuration is $\hat\Sigma$, and $g$ is the prescribed traction on the rest of the fluid boundary. The reduced pressure model represents the added-mass effect in the tangent calculation. The residual still uses the full time step.

At time $t^n$ take the fluid domain, velocity and pressure and the structure displacement and velocity as given. Write $d_\Sigma^n$ for the interface displacement and $w_\Sigma^n,w_\Sigma^{n-1}$ for the two interface velocities used in prediction. Fix $\delta t>0$, a reference displacement of size $|d_{\rm ref}|>0$ and tolerances $\varepsilon,\varepsilon_{\rm lin}>0$. The discretized solves are inputs to the iteration. Write $|\cdot|$ for the residual or displacement norm in the relevant discrete space.

1. **Predict.** Start at $k=0$ with

    $$
    x_0=d_\Sigma^n+\frac{3\delta t}{2}w_\Sigma^n-\frac{\delta t}{2}w_\Sigma^{n-1}.
    $$

2. **Evaluate the full residual.** For the current interface guess $x_k$, use $(x_k-d_\Sigma^n)/\delta t$ on the interface, with displacements compared on $\hat\Sigma$. Compute the harmonic extension of that velocity on the current mesh. Denote the mesh velocity by $w_F$ and move to $\Omega_{F,k+1}^{n+1}=\Omega_F^n+\delta t\,w_F$. Solve the fluid equations there by implicit Euler with this interface velocity and obtain the interface force $\mathcal F(x_k)$ from the variational residual. Advance the structure by the midpoint scheme, using Newton–Raphson for a nonlinear structure, and keep its tangent $DK_{k+1}^{n+1}$. Denote the returned interface displacement by $y_k=\mathcal S(\mathcal F(x_k))$. Set $R_k=x_k-y_k$.
3. **Test and correct.** If $|R_k|/|d_{\rm ref}|\le\varepsilon$, accept the domain, fluid velocity and pressure, and structure displacement and velocity just computed in step 2, and advance to the next time step. Otherwise fix coordinates on the reference interface displacement space $D=\mathbb R^m$ for this inner solve. Require a fixed linear response $\widetilde R'_k:D\to D$ on the moved geometry, with the same transport, solvers and trace for every product. Use its matrix in these coordinates, the Euclidean residual norm and the right-hand side $-R_k$ in the same coordinates. Apply GMRES to

    $$
    \widetilde R'_k\,s=-R_k.
    $$

    Evaluate each product on $\Omega_{F,k+1}^{n+1}$ with the retained structure tangent, tracing the structure increment back to $D$ before subtracting. Take the first GMRES index at which $|{-R_k}-\widetilde R'_k s|<\varepsilon_{\rm lin}|R_k|$. As conventions here, use the given initial guess for the linear solve, allow any qualifying iterate at the first such index, and make no outer update if there is no such index.
4. **Update the guess.** Put $x_{k+1}=x_k+\lambda_k s$. Use $\lambda_k=1$ if the full step decreases the residual norm, and a line search otherwise. Increase $k$ by one and return to step 2. The new guess is not defined by assigning it the uncorrected output $y_k$.

In derivative notation, the exact tangent $I-\mathcal S'(\mathcal F(x_k))\mathcal F'(x_k)$ is replaced by $I-\mathcal S'(\mathcal F(x_k))\widetilde{\mathcal F}'(x_k)$, where $I$ is the identity and $\widetilde{\mathcal F}'$ is the reduced pressure-force response. The interface equation itself is unchanged. No invertibility or termination is asserted.

## Depends on

- [Interface residual for implicit fluid–structure coupling](interface-residual.md), for the full operators and the equation at the end of the step.
- [Fixed-domain pressure model for fluid–structure coupling](reduced-pressure-model.md), for the inviscid approximation used only in forming the tangent.
- [Matrix-free action of the reduced interface tangent](matrix-free-interface-tangent.md), for the product in the inner iteration.
- [GMRES iterate](../../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/is-gmresiterate.md), on the finite-dimensional real interface variables.
- [Linear map](../../../../../../Algebra/modules/linear-map.md), for the fixed operator in each GMRES solve.
- [Finite-dimensional vector space](../../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md), for the discretized interface.
- [Normed vector space](../../../../../../Analysis/banach-spaces/normed-spaces/normed-space.md), for the two stopping tests and the line search.
- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), for the tangent notation.
- Harmonic mesh extension, the implicit Euler fluid solve with prescribed interface velocity and the variational interface force.
- The midpoint structure solve, its Newton–Raphson iteration in the nonlinear case and its tangent operator.
- A line search for decreasing the norm of the full residual.

## Proof depends on

None; this is a definition.

## Expansion

Specify the harmonic extension and moving-domain fluid problem (17)–(18), the force extraction (19) and the structure step (20) with its tangent solve. Give the discrete pressure solver and test-function transport used in the matrix-free action. Specify the line search separately from the outer acceptance test and the strict linear stopping test.

## Sources

- Jean-Frédéric Gerbeau and Marina Vidrascu, [*A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*](https://www.numdam.org/item/10.1051/m2an:2003049.pdf), *ESAIM: Mathematical Modelling and Numerical Analysis* **37** (4), 2003, 631–647, §2.1, pp. 632–633, (1)–(2), §2.2, pp. 633–634, (3)–(8), §3.1, pp. 635–636, (15), §4.1, pp. 636–637, (17)–(21), Remark 4.1 and §4.3, p. 638, and §4.4, pp. 639–640, steps 1–4 and Remark 4.4.
