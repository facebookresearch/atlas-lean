# Positivity of an initially present species

Let $c:[0,\infty)\to\mathbb R_{\geq 0}^d$ be a solution of a [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md) with $d$ species and finitely many reactions. The piecewise differentiable rates satisfy $\eta<\kappa_r(t)<1/\eta$ for some common $0<\eta<1$, every reaction $r$ and every $t\geq 0$.

Fix a species $i$. Write $F_t$ for the [mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md) with rates $\kappa(t)$, and $c^{i,u}(t)$ for $c(t)$ with coordinate $i$ replaced by $u\in\mathbb R$. Consider the scalar equation for this species,

$$
\dot c_i(t)=G(t,c_i(t)),\qquad G(t,u)=F_t(c^{i,u}(t))_i.
$$

Suppose $G(t,0)\geq 0$ for every $t\geq 0$, $G(\cdot,u)$ is Borel measurable for each $u$, and $G$ is [locally Lipschitz in the scalar state uniformly on compact sets](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/uniform-local-lipschitz-condition-in-the-state.md).

If $c_i(0)>0$, then $c_i(t)>0$ for every $t\geq 0$. Other species may have zero initial concentration, and the reaction set may be empty.

## Depends on

- [$\kappa$-variable mass-action system](kappa-variable-mass-action-system.md)
- [Mass-action vector field](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Local Lipschitz control in the scalar state, uniform in time](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/uniform-local-lipschitz-condition-in-the-state.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- M. C. F. Chaves, [*Observer Design for a Class of Nonlinear Systems, with Applications to Biochemical Networks*](https://www-sop.inria.fr/members/Madalena.Chaves/artigos/chaves-thesis2003.pdf), PhD thesis, Rutgers University (2003), Appendix C, (C.1) and Lemma C.0.2, p. 145 (the scalar positivity criterion, here with $F=G$); §2.5.1, pp. 29–31 (the single-coordinate equation).
- M. Chaves, [*Input-to-State Stability of Rate-Controlled Biochemical Networks*](https://www-sop.inria.fr/members/Madalena.Chaves/artigos/chaves-SIAM2005.pdf), SIAM J. Control Optim. 44 (2005), 704–727, §2, (2.1)–(2.3), pp. 706–707, Definition 3.1, p. 712, and Proposition 5.1 and its proof, p. 717 (positive-orthant invariance for time-dependent inputs in the zero-deficiency setting, not a general network theorem).
