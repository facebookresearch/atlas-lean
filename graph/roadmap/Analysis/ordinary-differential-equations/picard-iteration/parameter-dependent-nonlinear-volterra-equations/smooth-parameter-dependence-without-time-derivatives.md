# Parameter derivatives of the Volterra solution with continuous time data

Assume the common-interval hypotheses of the nonlinear Volterra equation, with $M>0$ and $T_0=\min(T,\delta/M)$ from the uniform tube bound. To read ordinary parameter derivatives, take $\Lambda$ to be a compact box with nonempty interior, and take the data with derivatives defined on neighborhoods of the state and parameter sets. For an integer $r\ge1$, suppose $k$ has continuous partial derivatives in $\lambda$ through order $r$, and $K$ has continuous partial derivatives in $(x,\lambda)$ through order $r$, all jointly continuous with the time variable. Then the solution has continuous partial derivatives through order $r$ in $\lambda$ on the common time interval for interior parameter values. No time differentiability of either datum is needed for this conclusion.

## Depends on

- [A nonlinear Volterra equation with a time-dependent free term](a-volterra-equation-with-a-time-dependent-free-term.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [A common existence interval and deviation estimate for the Volterra solution](common-existence-interval-and-deviation-from-the-free-term.md): first obtain the continuous solution. Subtract the free term before differentiating the Picard recursion, so that the shifted kernel contains the dependence of the free term on the parameter.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): at each finite iterate the chain rule gives the parameter derivative of the shifted integrand. Its continuous derivatives are bounded on a local compact tube, so the derivative passes under the finite integral; reverse endpoints when necessary.

## Expansion

Attach convergence of the coupled iterates for the curve and its parameter derivative in (9.55), identification of their limit by Corollary 9.14, and the induction on the derivative order.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=282), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §9.4, Theorem 9.16, last assertion, p. 271, and the differentiated fixed-point argument (9.55), p. 272; Corollaries 9.14–15, pp. 270–271.
