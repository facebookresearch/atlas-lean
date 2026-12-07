# Carbamino formation on hemoglobin

Carbon dioxide binds reversibly to uncharged amino groups of hemoglobin and forms a carbamate, releasing one hydrogen ion: $\mathrm{Hb{-}NH_2}+\mathrm{CO_2}\rightleftharpoons\mathrm{Hb{-}NH{-}COO^-}+\mathrm H^+$. With one apparent equilibrium constant for the reaction, the fraction of the amino groups that carry carbon dioxide rises with the carbon dioxide concentration and falls with the hydrogen-ion concentration.

**Setting.** Consider the amino groups of hemoglobin that can take part in the reaction, in two states: uncharged, $\mathrm{Hb{-}NH_2}$, and carbamate, $\mathrm{Hb{-}NH{-}COO^-}$. Let $a>0$ and $b\ge0$ be their concentrations, $T=a+b$ the total, $c>0$ the concentration of dissolved carbon dioxide and $h>0$ the hydrogen-ion concentration, all in one concentration unit, so that $K$ is a concentration. The apparent equilibrium constant is

$$
K=\frac{b\,h}{a\,c},\qquad K>0,
$$

taken at fixed temperature, oxygen saturation of the hemoglobin and other conditions. The page does not give a value for $K$ and does not say which amino groups of hemoglobin are involved.

**Statement.** The reaction is balanced in C, H, O and charge, and the carbamate fraction is

$$
f=\frac{b}{T}=\frac{K\,c}{h+K\,c}.
$$

1. In the reaction, each carbamate formed releases exactly one hydrogen ion: the left side has charge $0$ and the right side has charge $(-1)+(+1)=0$, with one carbon, two oxygens and two hydrogens on each side.
2. At fixed $K$ and $h$ the fraction $f$ is strictly increasing in $c$, and at fixed $K$ and $c$ it is strictly decreasing in $h$. Also $f=\tfrac12$ if and only if $K\,c=h$.
3. At the same $c$ and $h$, a larger $K$ gives a larger $f$. If the constant of the deoxygenated form is larger than that of the oxygenated form, $K_{\text{deoxy}}>K_{\text{oxy}}$, then deoxygenated hemoglobin carries the larger carbamate fraction.

## Context

Undergraduate biochemistry and physiology. The sources say that carbon dioxide binds to amino groups of the globin, not to the heme iron, and that the main carbamino compound in blood is carbamino hemoglobin, $\mathrm{Hb{-}NH{-}COO^-}$; that it forms from neutral amino groups, reversibly; and that deoxygenated hemoglobin binds more carbon dioxide than oxygenated hemoglobin at the same carbon dioxide pressure and pH (the Haldane effect). The sources do not print the reaction with the hydrogen ion; the page writes it so that atoms and charge balance, as item 1 shows. The sources also give different shares of the carbon dioxide of blood that is carried as carbamino hemoglobin (the anatomy textbook says about 20 percent bound by hemoglobin, the intensive-care review about 5 percent of the total carbon dioxide content), so the page states no share. Items 2 and 3 are computed here from the equilibrium relation; they are not quoted from the sources. The page models one apparent equilibrium for the amino groups as a whole; it does not describe individual sites, the kinetics of the reaction, or the other ways blood carries carbon dioxide. For the effect of carbon dioxide and pH on oxygen binding see the [Bohr effect](bohr-effect.md) and the [oxygen–hemoglobin dissociation curve](oxygen-hemoglobin-dissociation-curve.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

*Source status.* The textbook source gives the reversible binding of carbon dioxide to hemoglobin as $\mathrm{CO_2}+\mathrm{Hb}\leftrightarrow\mathrm{HbCO_2}$ without the amino group or the proton. The reviews name the amino group and the carbamate, $\mathrm{R{-}NH_2}$ and $\mathrm{Hb{-}NH{-}COO^-}$. The reaction with $\mathrm H^+$ is the balanced form of these, and $K$ is defined from it here; the sources print no value of $K$.

*Proof.* From $K=b\,h/(a\,c)$ we get $b=K\,c\,a/h$, so $T=a+b=a\,(h+K\,c)/h$ and $f=b/T=K\,c/(h+K\,c)=1/(1+h/(K\,c))$. This is strictly increasing in $K\,c/h>0$, which gives item 2 and item 3, and $f=\tfrac12$ exactly when $h/(K\,c)=1$.

*Check of item 1.* The left side $\mathrm{Hb{-}NH_2}+\mathrm{CO_2}$ has one more carbon and two more oxygens than $\mathrm{Hb{-}NH_2}$ and no charge. The right side replaces one hydrogen of the amino group by $\mathrm{COO^-}$ and adds $\mathrm H^+$, so it has the same atoms and a net charge of $-1+1=0$.

*Worked value.* If $K\,c=h$ then $f=\tfrac12$; if $K\,c=3h$ then $f=3/4$.

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, Rice University (2022), Section 22.5 "Transport of Gases", <https://openstax.org/books/anatomy-and-physiology-2e/pages/22-5-transport-of-gases>, "Carbaminohemoglobin": carbon dioxide binds amino acid moieties on the globin portions of hemoglobin, not iron, to form carbaminohemoglobin; the reversible reaction $\mathrm{CO_2}+\mathrm{Hb}\leftrightarrow\mathrm{HbCO_2}$ depends on the partial pressure of carbon dioxide; about 20 percent of carbon dioxide is bound by hemoglobin.
- L. I. Blake and M. J. Cann, "Carbon dioxide and the carbamate post-translational modification", *Frontiers in Molecular Biosciences* 9 (2022), 825706, <https://doi.org/10.3389/fmolb.2022.825706> (CC BY), read in the Europe PMC full text of PMC8920986, "Introduction" and "CO2 and Haemoglobin": carbamate formation by the reversible reaction of carbon dioxide with neutral amine groups; carbamate at the N-terminal amino groups of human deoxyhemoglobin; carbon dioxide binding is oxygen-linked, in that at constant carbon dioxide pressure and pH deoxyhemoglobin forms more hemoglobin–carbon dioxide than hemoglobin–oxygen.
- J. Mallat et al., "Use of CO2-derived variables in critically ill patients", *Annals of Intensive Care* 15 (2025), 142, <https://doi.org/10.1186/s13613-025-01569-2> (CC BY 4.0), read in the Europe PMC full text of PMC12463780, sections "Transport of CO2 content in blood" and "The CO2 dissociation curve": carbamino compounds are carbon dioxide linked to amino groups, $\mathrm{R{-}NH_2}$, of proteins, carbamino hemoglobin ($\mathrm{Hb{-}NH{-}COO^-}$) being the most important, about 5 percent of the total carbon dioxide content of blood; carbon dioxide has a greater affinity for reduced than for oxygenated hemoglobin (the Haldane effect), so hemoglobin carries less carbon dioxide as carbamino compound as it is saturated with oxygen.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 3, "Globular Proteins", Section II.E.4, "Carbon dioxide binding".
