# Hegedus-Cowin small-strain adaptive elasticity theorem

In Cowin and Hegedus's small-strain adaptive elasticity, bone is a linear elastic solid whose volume fraction remodels with strain; for compatible tractions and initial data strictly inside the admissible range, the coupled problem has a unique solution for a positive time.

Let $\Omega\subset\mathbb{R}^3$ be bounded, connected, with $C^{1,\alpha}$ boundary, $0<\alpha<1$, loaded by tractions $\mathbf t\in C^{0,\alpha}(\partial\Omega)$ with zero total force and moment. Let $\sigma=C(e)\varepsilon(\mathbf u)$ with $C$ smooth in $e$ and uniformly positive definite for $e\in[e_-,e_+]$, and let $\dot e=a(e)+A(e):\varepsilon(\mathbf u)$ with smooth $a,A$. Let $e_0\in C^{0,\alpha}(\overline\Omega)$ take values in $[e_-+\eta,e_+-\eta]$ for some $\eta>0$.

**Theorem (Cowin and Hegedus, 1976; Hegedus and Cowin, 1976).** Under the hypotheses above, for each $e\in C^{0,\alpha}(\overline\Omega)$ with values in $[e_-,e_+]$ the traction problem has a solution $\mathbf u\in C^{1,\alpha}(\overline\Omega)$, unique up to rigid motions, and there is $T>0$ such that the coupled problem has a unique solution

$$
e\in C^1\bigl([0,T];C^{0,\alpha}(\overline\Omega)\bigr),\qquad e(\cdot,0)=e_0 ,
$$

with values in $(e_-,e_+)$ for all $t\in[0,T]$ and strain $\varepsilon(\mathbf u)\in C([0,T];C^{0,\alpha}(\overline\Omega))$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [Existence and uniqueness of weak solutions in linear elastostatics](../../../../Physics/elasticity-and-structures/linear-elastostatics/existence-and-uniqueness-of-weak-solutions-in-linear-elastostatics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Adaptive elasticity with Hoelder-continuous volume-fraction field, compatible tractions and the elastostatic traction problem
2. Schauder estimates giving C^{1,alpha} displacements unique up to rigid motions and locally Lipschitz dependence of the strain on the volume fraction
3. Picard iteration in C^{0,alpha} for the remodeling equation and preservation of the admissible interval for short time from an initial margin

## Sources

- [S. C. Cowin and D. H. Hegedus, *Bone remodeling I: theory of adaptive elasticity*, J. Elasticity 6 (1976), 313-326](https://doi.org/10.1007/BF00041724)
- [D. H. Hegedus and S. C. Cowin, *Bone remodeling II: small strain adaptive elasticity*, J. Elasticity 6 (1976), 337-352](https://doi.org/10.1007/BF00040896)
