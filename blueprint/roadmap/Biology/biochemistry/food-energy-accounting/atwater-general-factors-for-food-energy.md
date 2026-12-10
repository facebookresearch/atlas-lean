# Atwater general factors for food energy

The Atwater general factors give the energy of a food as 4 kilocalories per gram of carbohydrate, 9 per gram of fat and 4 per gram of protein, so the energy is linear in the three masses and a gram of fat counts for $9/4$ times a gram of carbohydrate or protein.

**Definition.** Let $m_{\mathrm{carb}}$, $m_{\mathrm{fat}}$ and $m_{\mathrm{prot}}$ be real numbers $\ge0$, the masses in grams of carbohydrate, fat and protein in a portion of food, with the carbohydrate taken as determined by difference, so that it includes fibre, as Atwater did. The *Atwater energy* of the portion, in kilocalories, is

$$
E=4\,m_{\mathrm{carb}}+9\,m_{\mathrm{fat}}+4\,m_{\mathrm{prot}}.
$$

Write $M=m_{\mathrm{carb}}+m_{\mathrm{fat}}+m_{\mathrm{prot}}$ for the total mass of the three.

**Statement.**

1. $E$ is linear in the three masses, so the Atwater energy of two portions eaten together is the sum of their Atwater energies, and $E=0$ exactly when $M=0$.
2. If $M>0$, the energy per gram of the three together is

    $$
    \frac{E}{M}=4+5\,\frac{m_{\mathrm{fat}}}{M},
    $$

    which lies between $4$ and $9$ kcal/g, equals $4$ exactly when $m_{\mathrm{fat}}=0$ and equals $9$ exactly when $m_{\mathrm{carb}}=m_{\mathrm{prot}}=0$.
3. If $E>0$, the shares of the energy from carbohydrate, fat and protein are $4m_{\mathrm{carb}}/E$, $9m_{\mathrm{fat}}/E$ and $4m_{\mathrm{prot}}/E$; they add to $1$, and the fat share is $9m_{\mathrm{fat}}/(4M+5m_{\mathrm{fat}})$.
4. Replacing $x$ grams of carbohydrate by $x$ grams of fat, where $0\le x\le m_{\mathrm{carb}}$, raises $E$ by $5x$ kcal, and the same holds for $x$ grams of protein with $0\le x\le m_{\mathrm{prot}}$. The ratio of the fat factor to either of the others is $9/4=2.25$.

## Context

Food energy accounting. The report cited below says that the Atwater general factor system was developed at the end of the nineteenth century, is based on the heats of combustion of protein, fat and carbohydrate corrected for losses in digestion, absorption and urinary excretion of urea, and uses a single factor for each of the three regardless of the food in which it is found. It prints 17 kJ/g (4.0 kcal/g) for protein, 37 kJ/g (9.0 kcal/g) for fat and 17 kJ/g (4.0 kcal/g) for carbohydrate, and gives 1 kcal $=4.184$ kJ. The page uses the kilocalorie values only: $4\times4.184=16.736$ and $9\times4.184=37.656$, so the printed kilojoule values are not exact conversions of the kilocalorie ones. The same report adds alcohol at 7 kcal/g in the same system and lists other, more detailed factor systems; this page has no alcohol or fibre term and does not use them. The energy is an estimate by convention, not a measurement of any food. It is a different quantity from the [respiratory quotient of a fuel](../metabolism-and-bioenergetics/respiratory-quotient-of-complete-fuel-oxidation.md) and is not the 3,500 kcal figure of the [static 3,500 kcal per pound rule](../metabolism-and-bioenergetics/static-3500-kcal-per-pound-rule.md). Items 1–4 are computed here from the definition; they are not quoted from the sources.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Source status.* The three factors and their use for every food are printed by the report. The linearity, the energy per gram, the shares and the exchange of fat for the other two are computed here from the definition.

*Derivation.* Item 1: $E$ is a sum of non-negative multiples of non-negative masses, so it is zero only when all three masses are zero. Item 2: $E=4M+5m_{\mathrm{fat}}$, and $0\le m_{\mathrm{fat}}\le M$. Item 3: the three terms of $E$ add to $E$, and $E=4M+5m_{\mathrm{fat}}$. Item 4: the change of $E$ is $9x-4x=5x$.

## Sources

- Food and Agriculture Organization of the United Nations, *Food energy – methods of analysis and conversion factors*, Report of a technical workshop, Rome, 3–6 December 2002, FAO Food and Nutrition Paper 77, FAO, Rome, 2003, <https://www.fao.org/4/y5022e/y5022e04.htm>: Chapter 3, Section 3.1 "Joules and calories" (1 kcal $=4.184$ kJ), Section 3.5.1 "The Atwater general factor system" (the basis of the system, the single factor for each substrate, the values 17 kJ/g and 4.0 kcal/g, 37 kJ/g and 9.0 kcal/g, 17 kJ/g and 4.0 kcal/g, and the alcohol value; carbohydrate by difference includes fibre), and the introduction to Chapter 3 (each component has a fixed factor that does not vary with the other components).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 27, "Nutrition: Overview and Macronutrients", Section III.A, "Energy content of food".
