# Mielke-Haskovec-Markowich theorem: uniform exponential entropy decay for detailed-balanced reaction-diffusion systems

For reaction-diffusion systems of mass-action reactions satisfying detailed balance, the relative entropy decays exponentially at a rate uniform over all initial data with the same conserved quantities.

Let a mass-action reaction network satisfy detailed balance, and consider $\partial_tc_i-\delta_i\Delta c_i=R_i(c)$, $i=1,\dots,n$, on a bounded Lipschitz domain $\Omega$ with no-flux boundary conditions and $\delta_i>0$. Fix the conserved quantities; assume, as in the source, that the corresponding class contains a unique positive equilibrium $w$ and no boundary equilibrium. Let $\mathcal H(c)=\sum_i\int\bigl(c_i\log(c_i/w_i)-c_i+w_i\bigr)$ and $\mathcal D(c)=-\frac{d}{dt}\mathcal H$ along solutions.

**Theorem (Mielke, Haskovec and Markowich, 2015).** Under the hypotheses above, there is $\kappa>0$, depending only on $\Omega$, the $\delta_i$, the reaction rates and the conserved quantities, such that the entropy-entropy production inequality holds for all nonnegative states in the class, and hence:

$$
\mathcal D(c)\ \ge\ \kappa\,\mathcal H(c),\qquad \mathcal H(c(t))\le e^{-\kappa t}\,\mathcal H(c(0)).
$$

The proof uses a convexification argument that reduces the functional inequality to finite-dimensional inequalities, and the decay transfers to $L^1$ convergence through the Csiszar-Kullback-Pinsker inequality.

## Depends on

None.

## Proof depends on

- [Csiszár–Kullback–Pinsker inequality for strictly positive distributions](../../../../InformationTheory/information-inequalities/csiszar-kullback-pinsker.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Detailed-balanced reaction-diffusion systems and the free energy.
2. Entropy production as the sum of diffusion and reaction parts.
3. Convexification and reduction to a finite-dimensional inequality.
4. Uniform exponential decay of entropy and $L^1$ convergence.

## Sources

- [A. Mielke, J. Haskovec and P. A. Markowich, *On uniform decay of the entropy for reaction-diffusion systems*, Journal of Dynamics and Differential Equations 27(3-4) (2015), 897-928.](https://doi.org/10.1007/s10884-014-9394-x)
