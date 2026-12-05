# Species amount vector in a sample

The species amount vector records how much of each specified species is present, in moles. Its entries are amounts, not concentrations or fractions; they need not sum to one.

Let $A$ be a finite index set of species and let $\Omega\subseteq\mathbb R^3$ be a measurable sample region of finite volume. For each $i\in A$, let $c_i$ be its nonnegative, measurable, integrable amount concentration on $\Omega$, expressed in mol/m³. With $dV$ the volume measure in m³, define $n\in\mathbb R_{\geq 0}^{A}$ by

$$
n_i=\int_{\Omega} c_i(x)\,dV(x)\qquad(i\in A).
$$

An absent species has amount zero. In a homogeneous sample of positive volume $V$, the constant concentration $c_i$ gives $n_i=V c_i$; recovering concentration from amount requires dividing by that positive volume. The integral itself is defined even for a region of zero volume. Specifying the species matters: an amount of molecules and an amount of their constituent atoms count different entities.

## Depends on

- [Amount of substance of a sample](amount-of-substance-and-molar-mass/amount-of-substance.md)
- [Amount concentration per volume of solution](../solutions-and-aqueous-equilibria/concentration-units-of-solutions/molarity.md)
- [Dimension of amount concentration](../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/concentration.md)
- [Lebesgue integral](../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Integral of a constant](../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md), applied to volume restricted to the sample, gives the homogeneous formula.

## Sources

- BIPM, *SI Brochure*, 9th ed., Appendix 2, [Mise en pratique for the definition of the mole](https://www.bipm.org/documents/20126/41489679/SI-App2-mole.pdf/be4dea74-a526-e49b-f497-11b393665401), version 2 (May 2025), §2: the mole and the choice of elementary entity.
- J. B. Rawlings and J. G. Ekerdt, [*Chemical Reactor Analysis and Design Fundamentals*](https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/CHEMREACFUN-book-2nd-edition-7th-printing.pdf), 2nd ed., 7th printing, §4.1, Eq. (4.2), and §4.2, Eq. (4.3), p. 110: species inventory as a volume integral and its well-mixed specialization. The vector collects these scalar inventories in species order.
