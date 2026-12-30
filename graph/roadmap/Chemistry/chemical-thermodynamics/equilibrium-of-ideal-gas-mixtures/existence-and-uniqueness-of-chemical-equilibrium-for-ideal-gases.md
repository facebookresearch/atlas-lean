# Existence and uniqueness of chemical equilibrium for an ideal-gas mixture

This node covers the Gibbs-minimization characterization of chemical equilibrium. Consider $N$ ideal-gas species at fixed temperature
$T > 0$ and pressure $p > 0$, with standard chemical potentials $\mu_i^\circ(T)$, element-composition matrix $A$ (entry $A_{ki}$ is the number of
atoms of element $k$ in species $i$, every species containing at least one atom) and element totals $b = A n^0$ for some $n^0 \ge 0$. The Gibbs energy

$$G(n) = \sum_{i=1}^N n_i\Big(\mu_i^\circ(T) + RT\ln\frac{n_i\,p}{n_{\mathrm{tot}}\,p^\circ}\Big), \qquad n_{\mathrm{tot}} = \sum_i n_i,$$

extended by continuity where some $n_i = 0$, attains its minimum on the polytope $\{n \ge 0 : An = b\}$. If this polytope contains a point
with all $n_i > 0$, the minimizer is unique and strictly positive, and it is characterized by $\mu_i^\circ(T) + RT\ln(n_i p/(n_{\mathrm{tot}}p^\circ)) = \sum_k \lambda_k A_{ki}$
for some multipliers $\lambda$, the law of mass action in element-potential form.

## Expansion

The pages linked below state, when the rows of $A$ are linearly independent and fewer than the species and the polytope contains a strictly positive point, that every minimizer is strictly positive, that the minimizer is unique, and the element-potential form of the minimum condition at a strictly positive point. Two steps remain. Existence: the polytope is nonempty, since it contains $n^0$, and compact, since it is closed and, the entries of $A$ being atom counts with every species containing an atom, every point $n$ of it has $n_i \le \sum_k b_k$; $G$ is continuous on it, by the continuity of $x \ln x$ on $[0, \infty)$ (when $b = 0$ the polytope is $\{0\}$), so a continuous function on a nonempty compact set attains its minimum. Rank reduction: deleting linearly dependent rows of $A$, with the matching entries of $b$, leaves the polytope unchanged, and multipliers for the remaining rows serve for $A$ with $\lambda_k = 0$ on the deleted rows; if $N$ linearly independent rows remain, the polytope is the single point $n^0$, which is then the strictly positive point, and the multipliers come from the invertible square matrix of the remaining rows. Coupling the equilibrium composition to an adiabatic energy balance is a separate node.

## Depends on

- [Gibbs energy of an ideal-gas mixture](gibbs-energy-of-an-ideal-gas-mixture.md)

## Proof depends on

- [Minimizers of the Gibbs energy of an ideal-gas mixture are strictly positive](gibbs-energy-minimizers-are-strictly-positive.md)
- [Uniqueness of the Gibbs-energy minimizer of an ideal-gas mixture](uniqueness-of-the-gibbs-energy-minimizer.md)
- [Element-potential form of the Gibbs-energy minimum of an ideal-gas mixture](element-potential-form-of-the-gibbs-energy-minimum.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [The function $t \mapsto -t \log t$ is continuous](../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/continuity-of-neg-mul-log.md)

## Sources

- M. J. Moran and H. N. Shapiro, *Fundamentals of Engineering Thermodynamics*, 6th edition, Wiley, 2008, for chemical equilibrium and the equilibrium constant (not read; unverified).
- S. Gordon and B. J. McBride, *Computer Program for Calculation of Complex Chemical Equilibrium Compositions and Applications. I. Analysis*, NASA Reference Publication 1311, October 1994, §2.3, eqs. (2.5)–(2.11), pp. 4–5, for the Gibbs energy, the element balance and the Lagrange-multiplier condition. [NTRS record](https://ntrs.nasa.gov/citations/19950013764)
- J. M. Powers and S. Paolucci, "Uniqueness of chemical equilibria in ideal mixtures of ideal gases", *American Journal of Physics* 76 (2008), no. 9, pp. 848–855, §II and §III.B, pp. 848–853, for the positivity and uniqueness of the isothermal-isobaric equilibrium. [Author's copy](https://academicweb.nd.edu/~powers/paper.list/ajp.pdf)
