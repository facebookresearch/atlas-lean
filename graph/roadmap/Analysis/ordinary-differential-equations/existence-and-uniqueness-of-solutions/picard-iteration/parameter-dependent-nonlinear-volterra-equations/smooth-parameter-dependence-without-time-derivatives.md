# Parameter derivatives of the Volterra solution with continuous time data

Assume the common-interval hypotheses of the nonlinear Volterra equation, with $M>0$ and $T_0=\min(T,\delta/M)$ from the uniform tube bound. Take a compact parameter box $\Lambda$ with nonempty interior. On open neighborhoods $W$ of the state set and $P$ of $\Lambda$, assume $k$ extends to $I\times P$ and $K$ to $I\times W\times P$. For an integer $r\ge1$, all parameter derivatives of $k$ through order $r$ and all mixed state and parameter derivatives of $K$ through total order $r$ exist there and are jointly continuous with time. Each parameter derivative of the solution through order $r$ exists and is jointly continuous on $[-T_0,T_0]\times\operatorname{int}\Lambda$. No time derivative of the data is required.

## Depends on

- [A nonlinear Volterra equation with a time-dependent free term](a-volterra-equation-with-a-time-dependent-free-term.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on


- [A common existence interval and deviation estimate for the Volterra solution](common-existence-interval-and-deviation-from-the-free-term.md): first obtain the continuous solution. Subtract the free term before differentiating the Picard recursion, so that the shifted kernel contains the dependence of the free term on the parameter. With $y=x-k$, the shifted integrand is $F(s,y,\lambda)=K(s,k(s,\lambda)+y,\lambda)$. Thus $D_\lambda F=D_\lambda K+D_xK\,D_\lambda k$ at fixed $y$; the derivative iterate has the additional term $D_xK\,D_\lambda y$.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): at each finite iterate the chain rule gives the parameter derivative of the shifted integrand. Its continuous derivatives are bounded on a local compact tube, so the derivative passes under the finite integral; reverse endpoints when necessary.
- [The parameter-derivative update for a centered Volterra equation](volterra-parameter-derivative-update.md)
- [Moving-parameter iteration with summable composition bounds](moving-parameter-composition-convergence.md)
- [Identification of a continuous pointwise limit of derivatives](identify-continuous-derivative-limit.md)

## Expansion

Establish continuity of the [derivative update (9.55)](volterra-parameter-derivative-update.md) in the input curve for the supremum norm, as posed in §9.4, Problem 9.17, p. 275. Prove convergence of the coupled Picard iterates on the common time interval: use the converging state iterates as inputs to the derivative updates and verify the [summable composition bounds](moving-parameter-composition-convergence.md) in the derivative variable. Establish local uniform bounds for the derivative iterates and joint continuity of their limit, then apply the [continuous-limit case of Corollary 9.14](identify-continuous-derivative-limit.md) to identify that limit as the parameter derivative. Justify the induction for all higher parameter derivatives on the same time interval.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=282), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §9.4, Theorem 9.16, last assertion, p. 271, and the differentiated fixed-point argument (9.55), p. 272; Corollaries 9.14–15, pp. 270–271. The proof on p. 272 invokes continuity of the operator in the input curve; this step is posed as an exercise in Problem 9.17, p. 275.
