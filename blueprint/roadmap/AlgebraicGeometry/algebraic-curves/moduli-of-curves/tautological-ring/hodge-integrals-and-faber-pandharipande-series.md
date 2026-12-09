# Generating series of linear Hodge integrals and differential-operator reduction

The one-point linear Hodge integrals assemble into the closed generating series $\frac{t/2}{\sin(t/2)}$, and Mumford's Grothendieck–Riemann–Roch formula reduces arbitrary Hodge integrals over $\overline{\mathcal{M}}_{g,n}$ to pure $\psi$-class intersection numbers via differential operators.

Specifically:

1. **Faber–Pandharipande $\lambda_g$ generating series**: with the $g = 0$ constant term set to $1$,

$$1 + \sum_{g \ge 1} t^{2g} \int_{\overline{\mathcal{M}}_{g,1}} \psi_1^{2g-2} \lambda_g = \frac{t/2}{\sin(t/2)} = 1 + \frac{t^2}{24} + \frac{7 t^4}{5760} + \frac{31 t^6}{967680} + \cdots;$$

2. **Exponential differential-operator reduction**: writing $Z_{\mathrm{Hodge}}(\mathbf{t}; \mathbf{s}) = \exp\bigl(\sum_{g,n} \frac{\hbar^{2g-2}}{n!} \sum \int_{\overline{\mathcal{M}}_{g,n}} \exp(\sum_{k \ge 1} s_{2k-1} \operatorname{ch}_{2k-1}(\mathbb{E})) \prod_{i=1}^n \psi_i^{d_i} t_{d_i}\bigr)$, Mumford's GRR formula translates the insertion of $\operatorname{ch}_{2k-1}(\mathbb{E})$ into an explicit second-order linear differential operator

$$\frac{\partial Z_{\mathrm{Hodge}}}{\partial s_{2k-1}} = \frac{B_{2k}}{(2k)!} \left( \frac{\partial}{\partial t_{2k}} - \sum_{i \ge 0} t_i \frac{\partial}{\partial t_{i+2k-1}} + \frac{\hbar^2}{2} \sum_{a+b=2k-2} (-1)^a \frac{\partial^2}{\partial t_a \partial t_b} \right) Z_{\mathrm{Hodge}},$$

which uniquely determines every Hodge integral from the pure $\psi$-class partition function at $\mathbf{s} = 0$.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Mumford's Grothendieck–Riemann–Roch formula for $\operatorname{ch}(\mathbb{E})$](mumford-grr-formula-for-hodge-bundle.md)
- [The Faber–Pandharipande $\lambda_g$-theorem](faber-pandharipande-lambda-g-theorem.md)

## Sources

- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), §1.1–§1.2, Proposition 1 and Theorem 2, pp. 176–182, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
- C. Faber, *Algorithms for computing intersection numbers on moduli spaces of curves, with an application to the class of the locus of Jacobians*, in *New Trends in Algebraic Geometry*, LMS Lecture Note Series 264, Cambridge University Press, 1999, pp. 93–109, [https://doi.org/10.1017/CBO9780511721540.006](https://doi.org/10.1017/CBO9780511721540.006).
