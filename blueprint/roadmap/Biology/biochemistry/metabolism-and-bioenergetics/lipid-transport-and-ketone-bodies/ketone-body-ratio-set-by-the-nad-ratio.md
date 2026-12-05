# Ketone body ratio set by the NAD+/NADH ratio

When the 3-hydroxybutyrate dehydrogenase reaction is at equilibrium, the ratio of 3-hydroxybutyrate to acetoacetate is inversely proportional to the free NAD+/NADH ratio, so a lower NAD+/NADH ratio favors 3-hydroxybutyrate. Read the other way, the measured ketone body ratio gives the free NAD+/NADH ratio where the enzyme works.

**Setting.** 3-Hydroxybutyrate dehydrogenase (EC 1.1.1.30) catalyses

$$\text{(R)-3-hydroxybutyrate}+\mathrm{NAD^+}\rightleftharpoons\text{acetoacetate}+\mathrm{NADH},$$

written as a biochemical reaction at specified pH, without hydrogen ions or charge. Let $K'>0$ be its [apparent equilibrium constant](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md) at the stated pH and temperature, with concentrations in place of activities, and assume the reaction is at equilibrium. Write $B$ and $A$ for the concentrations of (R)-3-hydroxybutyrate and acetoacetate, and $\rho=[\mathrm{NAD^+}]/[\mathrm{NADH}]$ for the ratio of the free, unbound dinucleotides. All four concentrations $B$, $A$, $[\mathrm{NAD^+}]$ and $[\mathrm{NADH}]$ are positive.

**Statement.**

1. $\dfrac{B}{A}=\dfrac{1}{K'\rho}$.
2. For fixed $K'$, $B/A$ is strictly decreasing in $\rho$: lowering $\rho$ by any factor raises $B/A$ by the same factor.
3. $\rho=\dfrac{1}{K'}\cdot\dfrac{A}{B}$, so $K'$ and the measured ketone body ratio fix the free NAD+/NADH ratio.

## Context

Undergraduate biochemistry. The source states that acetoacetate is reduced to 3-hydroxybutyrate with NADH as the electron donor, that the balance between the two is set by the NAD+/NADH ratio, and that because the ratio is low during fatty acid oxidation, 3-hydroxybutyrate is favored; item 2 is that statement in exact form. Item 3 is the method of Williamson, Lund and Krebs, who measured the two ketone bodies in freeze-clamped rat liver and calculated the free mitochondrial NAD+/NADH ratio from them and the equilibrium constant, about 8 in well-fed rats and about 5 in starvation. They note that the free ratio differs greatly from the total ratio, because much more NADH than NAD+ is bound to protein, which is why $\rho$ above is the ratio of the free forms. No numerical value of $K'$ is used here.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)

## Expansion

At equilibrium, $K'=\dfrac{A\,[\mathrm{NADH}]}{B\,[\mathrm{NAD^+}]}=\dfrac{A}{B\rho}$. Solving for $B/A$ gives item 1 and solving for $\rho$ gives item 3. Item 2 holds because $1/(K'\rho)$ is $1/K'$ times $1/\rho$, and $1/\rho$ is strictly decreasing for $\rho>0$.

The IUBMB list writes the reaction with the hydrogen ion shown, (R)-3-hydroxybutanoate $+\ \mathrm{NAD^+}=$ acetoacetate $+$ NADH $+\ \mathrm H^+$. At specified pH the hydrogen ion is held in the apparent constant $K'$, as on the apparent equilibrium constant page, so $K'$ depends on pH. The reaction balances in C, N, O and P.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 16, "Fatty Acid, Triacylglycerol, and Ketone Body Metabolism", Section V.A, "Ketone body synthesis by the liver: ketogenesis": acetoacetate can be reduced to 3-hydroxybutyrate with NADH as the electron donor; the equilibrium between acetoacetate and 3-hydroxybutyrate is determined by the NAD+/NADH ratio, and because this ratio is low during fatty acid oxidation, 3-hydroxybutyrate synthesis is favored.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 1.1.1.30, 3-hydroxybutyrate dehydrogenase, (R)-3-hydroxybutanoate $+\ \mathrm{NAD^+}=$ acetoacetate $+$ NADH $+\ \mathrm H^+$ (created 1961).
- D. H. Williamson, P. Lund and H. A. Krebs, "The redox state of free nicotinamide-adenine dinucleotide in the cytoplasm and mitochondria of rat liver", *Biochemical Journal* 103(2) (1967) 514–527, <https://doi.org/10.1042/bj1030514>, abstract: the free NAD+/NADH ratio can be calculated from the measured concentrations of a dehydrogenase's substrates and its equilibrium constant; the 3-hydroxybutyrate dehydrogenase system reflects the ratio in the mitochondria; the mean ratio in liver mitochondria was about 8 in well-fed rats and fell to about 5 in starvation; free and total ratios differ greatly because much more NADH than NAD+ is protein-bound.
