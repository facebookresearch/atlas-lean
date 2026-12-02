# Nonoxidative phase of the pentose phosphate pathway

The transketolase and transaldolase reactions rearrange three pentose phosphates into two fructose 6-phosphate and one glyceraldehyde 3-phosphate, with no oxidation, no carbon dioxide and no nucleotide. The same reversible steps run backwards make ribose 5-phosphate from those glycolytic intermediates.

**Setting.** As for the [net reaction of glycolysis](net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. Each listed step is printed by the cited source, which describes them as reversible; the statement concerns reaction vectors, not the direction a cell runs them.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 4a | ribose-5-phosphate isomerase | ribulose 5-phosphate $\to$ ribose 5-phosphate |
| 4b | ribulose-5-phosphate 3-epimerase | ribulose 5-phosphate $\to$ xylulose 5-phosphate |
| 5 | transketolase | xylulose 5-phosphate $+$ ribose 5-phosphate $\to$ glyceraldehyde 3-phosphate $+$ sedoheptulose 7-phosphate |
| 6 | transaldolase | sedoheptulose 7-phosphate $+$ glyceraldehyde 3-phosphate $\to$ erythrose 4-phosphate $+$ fructose 6-phosphate |
| 7 | transketolase | xylulose 5-phosphate $+$ erythrose 4-phosphate $\to$ glyceraldehyde 3-phosphate $+$ fructose 6-phosphate |

**Statement.** Steps 5, 6 and 7 sum to

$$
2\,\text{xylulose 5-phosphate}+\text{ribose 5-phosphate}\longrightarrow2\,\text{fructose 6-phosphate}+\text{glyceraldehyde 3-phosphate},
$$

and with step 4a once and step 4b twice, three ribulose 5-phosphate give the same products.

1. Carbon is conserved, $3\times5=2\times6+3$, and so is phosphate; no NAD(P)H, carbon dioxide or nucleoside phosphate occurs.
2. With three copies of the [oxidative phase](oxidative-phase-of-the-pentose-phosphate-pathway.md):

    $$
    3\,\text{glucose 6-phosphate}+6\,\mathrm{NADP^+}+3\,\mathrm{H_2O}\longrightarrow2\,\text{fructose 6-phosphate}+\text{glyceraldehyde 3-phosphate}+6\,\mathrm{NADPH}+3\,\mathrm{CO_2}.
    $$

    All NADPH and carbon dioxide come from the oxidative steps.
3. *Reverse direction.* Steps 5–7 reversed, step 4b reversed twice and step 4a forward twice sum to

    $$
    2\,\text{fructose 6-phosphate}+\text{glyceraldehyde 3-phosphate}\longrightarrow3\,\text{ribose 5-phosphate},
    $$

    which makes ribose 5-phosphate with no oxidative step and no NADPH.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Oxidative phase of the pentose phosphate pathway](oxidative-phase-of-the-pentose-phosphate-pathway.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Oxidative phase of the pentose phosphate pathway](oxidative-phase-of-the-pentose-phosphate-pathway.md)

## Expansion

*Source status.* The steps and their reversibility are printed by Ahern, who also states that glyceraldehyde 3-phosphate and fructose 6-phosphate can be readily made into ribose 5-phosphate, so that nucleotide synthesis can continue even if the oxidative reactions are inhibited. The equations here are ordinary sums of the listed steps, computed here.

*Vector sum.* In steps 5–7, sedoheptulose 7-phosphate and erythrose 4-phosphate cancel, and glyceraldehyde 3-phosphate is formed twice and consumed once. Consequence 2 adds three copies of the oxidative net reaction to steps 4a, $2\times$4b and 5–7. Consequence 3 is the negative of the 5–7 sum, plus $-2\times$4b and $+2\times$4a.

*Consistency check.* Each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ for the Mg-free reference species (fructose 6-phosphate and glyceraldehyde 3-phosphate as on the glycolysis page, ribulose 5-phosphate as on the oxidative-phase page): ribose 5-phosphate $\mathrm{C_5H_9O_8P^{2-}}$ ($c=-11$), xylulose 5-phosphate $\mathrm{C_5H_9O_8P^{2-}}$ ($c=-11$), sedoheptulose 7-phosphate $\mathrm{C_7H_{13}O_{10}P^{2-}}$ ($c=-15$), erythrose 4-phosphate $\mathrm{C_4H_7O_7P^{2-}}$ ($c=-9$).

## Sources

- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.1 "Metabolism - Sugars", pentose phosphate pathway subsections "Isomerization", "Epimerization", "Transketolase reactions" and "Glycolysis intermediates", and Figure 6.49, <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.01%3A_Metabolism_-_Sugars>: reactions 4a, 4b, 5, 6 (transaldolase) and 7; "In the reversible reactions of the pentose phosphate pathway … GLYAL-3-P and F6P can be readily made into Ribose-5-phosphate for nucleotide synthesis"; and "Involvement of F6P in the pathway permits cells to continue making nucleotides (by making R-5-P) … even if the oxidative reactions of PPP are inhibited."
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "PPP" and Figure 10: the non-oxidative phase generates ribose 5-phosphate and glycolytic intermediates.
