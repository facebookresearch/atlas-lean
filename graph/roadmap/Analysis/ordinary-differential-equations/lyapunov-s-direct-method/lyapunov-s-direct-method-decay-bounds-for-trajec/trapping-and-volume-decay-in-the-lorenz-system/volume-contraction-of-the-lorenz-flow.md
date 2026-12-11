# Volume contraction of the Lorenz flow

Write $\Phi_t(u)$ for the value at time $t$ of the Lorenz solution starting at $u$ at time $0$, with $\sigma,r,b>0$. If $U\subseteq\mathbb R^3$ is bounded and open, then its image at any $t\ge0$ has Lebesgue volume

$$
\operatorname{vol}(\Phi_t(U))=e^{-(1+\sigma+b)t}\operatorname{vol}(U).
$$

## Depends on

- [Lorenz system with positive parameters](lorenz-system-with-positive-parameters.md)
- [Forward solution of an autonomous ODE](../../../lyapunov-s-indirect-method/is-forward-solution.md)
- [Euclidean Volume](../../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Forward existence for all Lorenz initial data](forward-existence-for-all-lorenz-data.md)
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md)
- [The derivative solves the variational equation](../../../dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Liouville's formula for the principal matrix solution](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
- [Divergence is the trace of the Jacobian](../../../../../ComputerScience/machine-learning/diffusion-and-flow-generative-models/divergence-eq-trace-jacobian.md): identify the trace in Liouville’s determinant formula with the divergence of the vector field.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiate the flow Jacobian integrated over the fixed bounded set $U$ in the proof of (8.28).

## Expansion

Attach the injectivity of the time map by uniqueness on trajectory segments, the local-in-time bound for differentiating its Jacobian integral on bounded $U$, and the specialization of (8.28) to the divergence (8.30) in Lemma 8.8 and its application, §8.2, pp. 236–237.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=248), AMS Graduate Studies in Mathematics 140, §8.2, pp. 236–237, Lemma 8.8, (8.28), and its Lorenz application (8.29)–(8.30).
