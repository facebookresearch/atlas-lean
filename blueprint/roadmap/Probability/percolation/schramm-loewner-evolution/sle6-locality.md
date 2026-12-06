# Locality of $\mathrm{SLE}_6$

Chordal $\mathrm{SLE}_6$ satisfies the locality property: before it hits a boundary hull $A$, its image under the conformal map removing $A$ is again chordal $\mathrm{SLE}_6$.

Let $A = \overline{A \cap \mathbb{H}}$ be a compact $\mathbb{H}$-hull bounded away from $0$ ($0 \notin A$), and let $\Phi_A : \mathbb{H} \setminus A \to \mathbb{H}$ be the unique conformal map fixing $0$ and $\infty$ with $\Phi_A(z)/z \to 1$ as $z \to \infty$. Let $(K_t)$ be chordal $\mathrm{SLE}_\kappa$ and let $\tau_A = \inf\{t \ge 0 : K_t \cap A \ne \emptyset\}$.

Up to time $\tau_A$, the mapped hulls $(\Phi_A(K_t))_{0 \le t < \tau_A}$ have the exact same law (after reparameterization by half-plane capacity) as chordal $\mathrm{SLE}_6$ stopped upon hitting $\Phi_A(\partial A \cap \mathbb{H})$, and $\kappa = 6$ is the unique value with this property.

## Depends on

- [Hydrodynamic normalization with half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)

## Proof depends on

- [Hydrodynamic normalization with half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](schramm-conformal-invariance-domain-markov-characterization.md)

## Sources

- G. F. Lawler, O. Schramm, and W. Werner, *Conformal restriction: the chordal case*, J. Amer. Math. Soc. 16 (2003), 917–955, [AMS](https://doi.org/10.1090/S0894-0347-03-00430-2), Proposition 5.1.
- G. F. Lawler, *Conformally Invariant Processes in the Plane*, Mathematical Surveys and Monographs 114, American Mathematical Society (2005), [AMS](https://doi.org/10.1090/surv/114), Chapter 6, Sections 6.5 and 6.6.
