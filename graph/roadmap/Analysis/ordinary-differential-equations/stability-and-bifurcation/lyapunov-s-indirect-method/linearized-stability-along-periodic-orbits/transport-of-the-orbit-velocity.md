# Transport of the velocity along a periodic orbit

Let $\gamma(t)=\Phi_t(x_0)$ be a nonconstant periodic solution of a $C^1$ autonomous vector field $f$. For any times $s,t$, the state derivative of the elapsed-time map carries the velocity at the base point to the velocity at the target point:

$$
D\Phi_{t-s}(\gamma(s))\,f(\gamma(s))=f(\gamma(t)).
$$

In particular $t\mapsto f(\gamma(t))$ is a solution of the first variational equation along $\gamma$.

## Depends on

- [First variational equation along a periodic solution](first-variation-along-a-periodic-solution.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Differentiability in the initial point](../../../dependence-on-initial-data/has-fderiv-at-solutions-initial.md)
- [The derivative solves the variational equation](../../../dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)

## Expansion

Attach the flow composition identity differentiated in the intermediate time $s$ in the proof of Lemma 12.1, §12.1, p. 316.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=327), AMS Graduate Studies in Mathematics 140, §12.1, p. 316, Lemma 12.1, (12.5)–(12.6) and the differentiation of the flow identity in its proof.
