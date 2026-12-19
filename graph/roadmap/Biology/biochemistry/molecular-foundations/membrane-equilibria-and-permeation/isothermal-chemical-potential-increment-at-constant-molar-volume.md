# Isothermal chemical-potential increment at constant molar volume

**Lemma.** Fix an absolute temperature $T>0$ and an open pressure interval $I$ on which the pure solvent $A$ is in a single liquid phase. Let $p$ be the initial pressure and $\Pi\ge 0$ the pressure increment, with $p,p+\Pi\in I$. Write $\mu_A^\circ(T,q)$ for the chemical potential at pressure $q\in I$, and let $\bar V_A$ be the solvent's volume per mole, assumed constant on $I$. Assume that $q\mapsto\mu_A^\circ(T,q)$ is differentiable on $I$ and obeys the isothermal pressure law

$$
\left(\frac{\partial\mu_A^\circ}{\partial q}\right)_T(T,q)=\bar V_A \qquad (q\in I).
$$

Then $\mu_A^\circ(T,p+\Pi)-\mu_A^\circ(T,p)=\bar V_A\Pi$.

**Proof.** At fixed $T$, integrate the assumed derivative from $p$ to $p+\Pi$. The integrand is constant, so the integral is $\bar V_A\Pi$.

## Depends on

- [Chemical potential from the entropy](../../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/chem-pot.md)

## Sources

- J. Gutow, [*Chem 370: Physical Chemistry 1 – Thermodynamics*, §1.8, “Colligative Properties”](https://chem.libretexts.org/@api/deki/pages/498601/pdf/1.8%253A%2bColligative%2bProperties.pdf), LibreTexts (University of Wisconsin Oshkosh), “Derivation of osmotic pressure equation form,” p. 10, displayed pressure-derivative identity and integral with bounds $p$ and $p+\Pi$; p. 11, first displayed equation evaluating the constant-volume integral as $V\Pi$.
