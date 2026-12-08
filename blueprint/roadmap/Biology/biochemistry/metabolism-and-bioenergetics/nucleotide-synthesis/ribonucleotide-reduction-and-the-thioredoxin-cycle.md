# Ribonucleotide reduction and the thioredoxin cycle

Ribonucleotide reductase turns a ribonucleoside diphosphate into the matching deoxyribonucleoside diphosphate. The reducing power passes through a chain: the enzyme's own pair of thiol groups, then thioredoxin, then thioredoxin reductase, then NADPH. Thioredoxin goes back to where it started, so the net reaction uses one NADPH per deoxyribonucleotide made.

**Setting.** As for the [net reaction of glycolysis](../net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. NDP is a ribonucleoside 5'-diphosphate and dNDP the 2'-deoxyribonucleoside 5'-diphosphate with the same base. $\mathrm{Trx(SH)_2}$ is reduced thioredoxin and $\mathrm{TrxS_2}$ is thioredoxin disulfide. The enzyme's own thiol groups are part of the catalyst and are counted inside step 1. Each step is the reaction printed by the IUBMB enzyme list, read in the direction of synthesis; both are printed there in the reverse direction.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | ribonucleoside-diphosphate reductase (EC 1.17.4.1) | NDP $+\ \mathrm{Trx(SH)_2}\to$ dNDP $+\ \mathrm{TrxS_2}+\mathrm{H_2O}$ |
| 2 | thioredoxin-disulfide reductase (EC 1.8.1.9) | $\mathrm{TrxS_2}+\mathrm{NADPH}\to\mathrm{Trx(SH)_2}+\mathrm{NADP^+}$ |

**Statement.**

1. The sum of steps 1 and 2 is
$$\mathrm{NDP}+\mathrm{NADPH}\longrightarrow\mathrm{dNDP}+\mathrm{NADP^+}+\mathrm{H_2O}.$$
2. Thioredoxin is a conserved moiety: it is oxidized in step 1 and reduced in step 2, and does not appear in the net reaction.
3. Making $n$ deoxyribonucleoside diphosphates by this route uses $n$ NADPH, whatever the base.

## Context

Undergraduate biochemistry. The source describes the same chain: the hydrogen atoms that reduce the 2'-hydroxyl group come from two sulfhydryl groups on the enzyme, which form a disulfide bond; the enzyme is reduced again by thioredoxin; and thioredoxin is reduced again by NADPH through thioredoxin reductase, a selenoprotein. The page covers the thioredoxin-dependent enzyme on diphosphates only. It does not cover the other enzyme classes, the allosteric control of the enzyme, or the reaction mechanism.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* Both steps are the reactions printed by the IUBMB enzyme list under the cited EC numbers; step 2 drops the hydrogen ion the list writes, as the setting says. The net reaction is the ordinary sum of the two steps, computed here.

*Vector sum.* $\mathrm{TrxS_2}$ is made in step 1 and used in step 2, and $\mathrm{Trx(SH)_2}$ the other way round, so both cancel; this gives items 1 and 2. Item 3 multiplies by $n$.

*Consistency check.* Each step balances in C, N, O, P and S, checked with ADP and dADP as the nucleotide pair and with the two thioredoxin forms differing only in hydrogen (hydrogen and charge are not tracked, as on the glycolysis page).

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section IV.A, "Ribonucleotide reductase": the immediate donors of the hydrogen atoms for the reduction of the 2'-hydroxyl group are two sulfhydryl groups on the enzyme itself (R1 subunit), which form a disulfide bond during the reaction; the source of the reducing equivalents for regenerating the reduced enzyme is thioredoxin; the reducing equivalents for regenerating reduced thioredoxin are provided by NADPH $+\ \mathrm H^+$, in a reaction catalysed by thioredoxin reductase, a selenoprotein.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 1.17.4.1, ribonucleoside-diphosphate reductase (2'-deoxyribonucleoside 5'-diphosphate $+$ thioredoxin disulfide $+\ \mathrm{H_2O}=$ ribonucleoside 5'-diphosphate $+$ thioredoxin; the disulfide bridge formed in the enzyme is reduced by thioredoxin; created 1972, modified 2017); EC 1.8.1.9, thioredoxin-disulfide reductase (thioredoxin $+\ \mathrm{NADP^+}=$ thioredoxin disulfide $+$ NADPH $+\ \mathrm H^+$; created 1972 as EC 1.6.4.5, transferred 2002).
