# Respiratory quotient of complete fuel oxidation

The respiratory quotient of a fuel is the carbon dioxide made divided by the oxygen used when the fuel is fully oxidized; for a fuel $\mathrm C_c\mathrm H_h\mathrm O_o$ it equals $4c/(4c+h-2o)$, which is $1$ for glucose and $16/23\approx0.70$ for palmitic acid.

**Setting.** A fuel is a compound with formula $\mathrm C_c\mathrm H_h\mathrm O_o$, where $c\ge1$ and $h,o\ge0$ are integers with $4c+h-2o>0$. Its *complete oxidation* is a reaction that takes the fuel and oxygen to carbon dioxide and water only,

$$\mathrm C_c\mathrm H_h\mathrm O_o+x\,\mathrm O_2\longrightarrow y\,\mathrm{CO_2}+z\,\mathrm H_2\mathrm O ,$$

balanced in C, H and O. Its *respiratory quotient* is the ratio $\mathrm{RQ}=y/x$ of moles of carbon dioxide made to moles of oxygen used.

**Statement.**

1. The balanced reaction is unique: $x=c+h/4-o/2$, $y=c$ and $z=h/2$. Hence

    $$\mathrm{RQ}=\frac{c}{c+h/4-o/2}=\frac{4c}{4c+h-2o}.$$

2. $\mathrm{RQ}=1$ exactly when $h=2o$, so every fuel of the form $\mathrm C_c(\mathrm H_2\mathrm O)_o$ has $\mathrm{RQ}=1$; $\mathrm{RQ}<1$ exactly when $h>2o$.
3. Glucose, $\mathrm C_6\mathrm H_{12}\mathrm O_6$: $x=6$, $y=6$, $\mathrm{RQ}=1$.
4. Palmitic acid, $\mathrm C_{16}\mathrm H_{32}\mathrm O_2$: $x=23$, $y=16$, $\mathrm{RQ}=16/23\approx0.696$.

## Context

Undergraduate biochemistry and nutrition. The source defines the respiratory quotient as the ratio of $\mathrm{CO_2}$ to $\mathrm O_2$, works the glucose (6 $\mathrm O_2$, 6 $\mathrm{CO_2}$) and palmitate (23 $\mathrm O_2$, 16 $\mathrm{CO_2}$) cases of items 3 and 4, and gives typical values of 1.0, 0.84 and 0.71 for carbohydrate, protein and fat, with a value near 0.8 for a mixed diet. Those three values are the source's figures for whole fuel classes, not results of this page. Protein contains nitrogen and sulfur, so it is outside the formula above.

The [alveolar gas equation](../../physiology/respiration/alveolar-gas-equation.md) uses the respiratory exchange ratio $R=\dot V_{\mathrm{CO_2}}/\dot V_{\mathrm O_2}$, the measured ratio of the same two gas flows for the whole body.

## Depends on

- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

Item 1: carbon balance gives $y=c$, hydrogen balance $2z=h$, and oxygen balance $o+2x=2y+z$, so $x=c+h/4-o/2$; the condition $4c+h-2o>0$ makes $x>0$. Item 2: $\mathrm{RQ}=1$ iff $4c=4c+h-2o$ iff $h=2o$, and $\mathrm{RQ}<1$ iff $h-2o>0$. Items 3 and 4 put $(c,h,o)=(6,12,6)$ and $(16,32,2)$ into item 1: $x=6+3-3=6$ and $x=16+8-1=23$.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 27, "Nutrition: Overview and Macronutrients", Section III.B, "Use of food energy in the body", and Figure 27.6, "Respiratory quotient (RQ)": the ratio of $\mathrm{CO_2}$ to $\mathrm O_2$ is the respiratory quotient; complete oxidation of glucose uses 6 $\mathrm O_2$ and produces 6 $\mathrm{CO_2}$, a ratio of 1; palmitate uses 23 $\mathrm O_2$ and produces 16 $\mathrm{CO_2}$, a ratio of about 0.7; RQ values of 1.0, 0.84 and 0.71 for carbohydrates, proteins and fats, and about 0.8 for a mixed diet.
