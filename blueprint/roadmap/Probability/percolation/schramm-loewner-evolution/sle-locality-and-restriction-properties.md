# Locality of $\mathrm{SLE}_6$ and restriction property of $\mathrm{SLE}_{8/3}$

Chordal $\mathrm{SLE}_6$ is the unique $\mathrm{SLE}_\kappa$ satisfying the locality property before hitting a boundary hull $A$, and chordal $\mathrm{SLE}_{8/3}$ is the unique simple $\mathrm{SLE}_\kappa$ satisfying conformal restriction with exponent $5/8$.

Let $A = \overline{A \cap \mathbb{H}}$ be a compact $\mathbb{H}$-hull bounded away from $0$ ($0 \notin A$), and let $\Phi_A : \mathbb{H} \setminus A \to \mathbb{H}$ be the unique conformal map fixing $0$ and $\infty$ with $\Phi_A(z)/z \to 1$ as $z \to \infty$. Let $(K_t)$ be chordal $\mathrm{SLE}_\kappa$ and let $\tau_A = \inf\{t \ge 0 : K_t \cap A \ne \emptyset\}$.

1. **Locality ($\kappa = 6$):** up to time $\tau_A$, the mapped hulls $(\Phi_A(K_t))_{0 \le t < \tau_A}$ have the exact same law (after reparameterization by half-plane capacity) as chordal $\mathrm{SLE}_6$ stopped upon hitting $\Phi_A(\partial A \cap \mathbb{H})$, and $\kappa = 6$ is the unique value with this property.

2. **Restriction ($\kappa = 8/3$):** for every such hull $A$, chordal $\mathrm{SLE}_{8/3}$ satisfies

    $$
    \mathbb{P}\bigl(\gamma([0, \infty)) \cap A = \emptyset\bigr) = \Phi_A'(0)^{5/8},
    $$

    and conditioned on $\{\gamma \cap A = \emptyset\}$, the law of $\Phi_A(\gamma)$ equals that of unconditioned $\mathrm{SLE}_{8/3}$.

## Depends on

- [Hydrodynamic normalization with half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](sle-phase-transitions-at-four-and-eight.md)

## Proof depends on

- [Hydrodynamic normalization with half-plane capacity](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/has-half-plane-capacity.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](schramm-conformal-invariance-domain-markov-characterization.md)
- [Phase transitions of chordal $\mathrm{SLE}_\kappa$ at $\kappa = 4$ and $\kappa = 8$](sle-phase-transitions-at-four-and-eight.md)

## Sources

- G. F. Lawler, O. Schramm, and W. Werner, *Conformal restriction: the chordal case*, J. Amer. Math. Soc. 16 (2003), 917–955, Theorem 3.1 and Theorem 6.1, [AMS](https://doi.org/10.1090/S0894-0347-03-00430-2).
- G. F. Lawler, *Conformally Invariant Processes in the Plane*, Mathematical Surveys and Monographs 114, American Mathematical Society (2005), [AMS](https://doi.org/10.1090/surv/114), Chapter 6, Section 6.5 and Section 6.6.
