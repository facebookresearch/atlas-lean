# Derivative of a variable-time section return

Let $M=D_x\Phi(T,x_0)$ and $A=DP_\Sigma(x_0)$ be the fixed-time and section-return linearizations of a nonconstant periodic orbit. For every tangent vector $v\in T_{x_0}\Sigma$,

$$Av=Mv+f(x_0)\,D\tau(x_0)[v].$$

Here $Av$ is viewed as a vector in the ambient space. The correction to the fixed-time derivative is in the flow direction: the nearby point returns at its own time, not necessarily at $T$.

## Depends on

- [Fixed-time and section-return linearizations](fixed-time-and-section-return-linearizations.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Return time to a transversal hypersurface](../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Joint differentiability of the solutions](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-fderiv-at-solutions.md): the time derivative at the reference hit equals $f(x_0)$ and the state derivative is $M$.
- [Chain rule for Jacobian matrices](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the return-time branch is obtained from $S(\Phi(t,y))=0$, with nonzero time derivative at the reference hit.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=328), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §12.2, p. 317, the differentiated return-time identity in the proof of Theorem 12.4 after (12.9); §6.4, p. 197, Lemma 6.9.
