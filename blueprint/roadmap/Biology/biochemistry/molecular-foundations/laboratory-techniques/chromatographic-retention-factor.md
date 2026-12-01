# Chromatographic retention factor

The retention factor of a sample component in column chromatography is $k=(t_R-t_M)/t_M$, its adjusted retention time in units of the hold-up time. If the component's distribution between the phases does not depend on its concentration, then $k$ is also the ratio of its amounts in the stationary and mobile phases. The fraction $R$ of it in the mobile phase is then $1/(1+k)$, and $t_R=t_M(1+k)$.

**Definition.** For an elution chromatogram, let $t_M>0$ be the hold-up time (the retention time of an unretained component) and $t_R\ge t_M$ the retention time of a sample component (times in s; volumes may replace times throughout). The adjusted retention time is $t_R'=t_R-t_M$ and the **retention factor** is

$$k=\frac{t_R'}{t_M}=\frac{t_R-t_M}{t_M}\ \ge0 .$$

Equivalently $t_R=t_M(1+k)$: the component spends on average $1+k$ times as long in the column as the mobile phase does.

When the distribution constant (the ratio of the component's concentrations in the stationary and mobile phases) is independent of its concentration, $k$ is also the equilibrium ratio of its amounts in the two phases, and the **retardation factor** $R$, the fraction of the component in the mobile phase at equilibrium, satisfies

$$k=\frac{1-R}{R},\qquad R=\frac{1}{1+k}=\frac{t_M}{t_R},\qquad 0<R\le1 .$$

For a retained component, $k>0$ (that is $t_R>t_M$ and $0<R<1$), the logarithm $\log_{10}k=\log_{10}\bigl((1-R)/R\bigr)$ is defined and corresponds to the $R_M$ value of planar chromatography.

The definition is operational: it reads two times off a chromatogram and implies nothing about which interaction (partition, adsorption, ion exchange) causes retention. Exclusion chromatography has its own retention parameters in the same recommendations (Sections 6.2.01–6.2.05, with retention measured from an unretained compound) and is outside the scope of this page. The equalities with $R$ rest on the linear-distribution assumption; under overload or a concentration-dependent isotherm, peaks distort and $k$ computed from $t_R$ is only an apparent value.

## Context

Undergraduate analytical chemistry and biochemistry. The retention factor normalizes retention for column length and flow rate, so it compares components on one system; separation of two components needs different $k$ values and peaks narrow enough not to overlap, which is the subject of plate theory and resolution. In ion-exchange chromatography of amino acids and proteins, retention depends on charge at the buffer pH and so on the [isoelectric point](../amino-acid-acid-base-chemistry/isoelectric-point.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. From $k=(1-R)/R$ one gets $R=1/(1+k)$, and with $t_R=t_M(1+k)$ that is $t_M/t_R$; the bounds follow from $t_R\ge t_M>0$. A formal counterpart takes $t_M>0$ and $t_R\ge t_M$ as reals and defines $k$ and $R=t_M/t_R$; the physical identification of $k$ with an amount ratio is a hypothesis of the model, not a lemma.

## Sources

- L. S. Ettre, "Nomenclature for chromatography (IUPAC Recommendations 1993)", *Pure and Applied Chemistry* 65(4) (1993) 819–872, <https://doi.org/10.1351/pac199365040819>; copy read at <https://publications.iupac.org/pac/1993/pdf/6504x0819.pdf>, Section 3.7.12 "Retention Factor ($k$)" (definition $k=V_R'/V_M=t_R'/t_M$, equality with the ratio of amounts when the distribution constant is independent of concentration, $k=(1-R)/R$, the former names capacity factor and partition ratio), 3.7.12.1 (logarithm of the retention factor), 3.7.13 "Retardation Factor ($R$)", Section 3.9 (distribution constants) and Section 6.2 (the separate retention parameters of exclusion chromatography).
- IUPAC, *Compendium of Chemical Terminology* (the Gold Book), entry "retention factor", <https://goldbook.iupac.org/terms/view/R05359>, quoting the same recommendations, p. 843, including $\kappa=\log_{10}k$ and its equivalence to $R_M$ in planar chromatography.
