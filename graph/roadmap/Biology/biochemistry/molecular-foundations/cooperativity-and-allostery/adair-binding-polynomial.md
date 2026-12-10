# Adair binding polynomial and fractional saturation

For a macromolecule with $N$ ligand sites under ideal mass action, the binding polynomial $P(x) = \sum_{i=0}^N \beta_i x^i$ in the free ligand concentration $x$ determines every ligation-state fraction $p_i(x) = \beta_i x^i / P(x)$ and the Adair fractional saturation $Y(x) = \frac{1}{N}\sum_{i=0}^N i\,p_i(x)$.

**Definition.** Consider a macromolecule $P$ with $N \ge 1$ binding sites for a ligand $X$, where $PX_i$ ($i = 0, \dots, N$) denotes the aggregate of all species with exactly $i$ ligands bound. Under the ideal mass-action modelling hypothesis, there exist fixed, concentration-independent macroscopic (overall, cumulative) association constants $\beta_0, \beta_1, \dots, \beta_N \ge 0$ with $\beta_0 = 1$ and $\beta_N > 0$ (units $\mathrm{M}^{-i}$) such that, at every free ligand concentration $x = [X] > 0$ and unliganded concentration $[P] = [PX_0] > 0$,

$$
[PX_i] = \beta_i\,[P]\,x^i \qquad (i = 0, \dots, N).
$$

For $x \ge 0$, the **Adair binding polynomial** and **species fractions** are

$$
P(x) = \sum_{i=0}^N \beta_i x^i, \qquad p_i(x) = \frac{\beta_i x^i}{P(x)} \qquad (i = 0, \dots, N),
$$

with $0^0 = 1$ so that $P(0) = 1$, $p_0(0) = 1$, and $p_i(0) = 0$ for $i \ge 1$. For every $x \ge 0$, $P(x) \ge 1$, $p_i(x) \ge 0$, and $\sum_{i=0}^N p_i(x) = 1$. The **mean occupancy** and **fractional saturation** (Adair equation) are

$$
\langle i \rangle(x) = \sum_{i=0}^N i\,p_i(x), \qquad Y(x) = \frac{\langle i \rangle(x)}{N} = \frac{1}{N}\,\frac{\sum_{i=1}^N i\,\beta_i x^i}{1 + \sum_{i=1}^N \beta_i x^i}.
$$

When $\beta_{i-1} > 0$, the $i$-th **stepwise (Klotz) association constant** is defined by $K_i = \beta_i / \beta_{i-1}$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Adair cumulative, stepwise, and independent-site constants](adair-cumulative-stepwise-and-independent-site-constants.md) relates the cumulative $\beta_i$, stepwise $K_i$, and identical independent-site microscopic constants $K$ via binomial statistical factors.
- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md) expresses $\langle i \rangle(x) = x\,P'(x)/P(x)$.
- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md) and [Koshland–Némethy–Filmer sequential allosteric model](knf-sequential-allosteric-model.md) give mechanistic families of Adair polynomials; the polynomial also parallels the [partition function of a finite system](../../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md).

## Sources

- M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6) (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106> (PMC3699289): sections "The Adair Equation" and "The Klotz Equation".
- H. Abeliovich, "An empirical extremum principle for the Hill coefficient in ligand-protein interactions showing negative cooperativity", *Biophysical Journal* 89(1) (2005), 76–79, <https://doi.org/10.1529/biophysj.105.060194> (PMC1366580): section "Theory", Eqs. (1)–(2).
- N. Kaihnsa, Y. Ren, M. Safey El Din and J. W. R. Martini, "Cooperativity, absolute interaction, and algebraic optimization", *Journal of Mathematical Biology* 81(4–5) (2020), 1169–1191, <https://doi.org/10.1007/s00285-020-01540-8> (PMC7557646): Section 2, Definitions 2.1–2.2 (microscopic weights, overall binding curve, and binding polynomial).
