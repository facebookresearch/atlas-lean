# Opposite-time strong limits of dilation cutoffs

Let $H_0=-\Delta$ on $L^2(\mathbb R^n)$, $f\in C_c^\infty((0,\infty))$, and $R\in\mathbb R$. In the indicated opposite time directions,

$$\operatorname{s-lim}_{t\to-\infty}P_D((R,\infty)) f(H_0)e^{-itH_0}=0,$$

$$\operatorname{s-lim}_{t\to+\infty}P_D((-\infty,-R)) f(H_0)e^{-itH_0}=0.$$

These are norm limits after applying the operators to each fixed vector. Here the dilation cutoff is on the output side.

## Depends on

- [Incoming and outgoing dilation subspaces](incoming-and-outgoing-dilation-subspaces.md)
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../../dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Rapid escape from a ball at the minimal speed](rapid-escape-from-a-ball-at-the-minimal-speed.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): taking adjoints reverses the product: the expanding ball is applied to the input of the adjoint estimate, and time changes sign.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the part of a fixed square-integrable vector outside balls of radius $2a|t|$ tends to zero in norm.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=300), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.2, Corollary 12.6 and its proof following (12.28), p. 288, using Lemma 12.5, p. 287.
