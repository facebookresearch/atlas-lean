# Products of cytosolic glycogen breakdown

In the cytosol, glycogen phosphorylase releases each residue it removes as glucose 1-phosphate, by phosphorolysis with inorganic phosphate, while debranching enzyme releases the residue at each α-1,6 branch point as free glucose, by hydrolysis. Bringing that free glucose to glucose 6-phosphate costs one ATP per branch residue.

**Setting.** As for the [cost of adding a glucosyl residue](cost-of-adding-a-glucosyl-residue-to-glycogen.md): biochemical reactants at specified pH, $\mathrm{Glyc}_n$ a glycogen molecule with $n$ residues, the difference of consecutive molecules one anhydroglucose residue. Only cytosolic breakdown by glycogen phosphorylase and glycogen debranching enzyme is considered; lysosomal breakdown is outside the boundary. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](atp-equivalent-count-of-a-reaction.md)). Each listed step is printed by the cited sources.

| Step | Enzyme activity | Reaction |
| --- | --- | --- |
| P | glycogen phosphorylase | $\mathrm{Glyc}_n+\mathrm P_{\mathrm i}\to\mathrm{Glyc}_{n-1}+$ glucose 1-phosphate |
| T | debranching enzyme, α-1,4-glucanotransferase | moves three residues of a four-residue branch stub to another chain; $\mathrm{Glyc}_n\to\mathrm{Glyc}_n$ |
| G | debranching enzyme, amylo-α-1,6-glucosidase | $\mathrm{Glyc}_n+\mathrm{H_2O}\to\mathrm{Glyc}_{n-1}+$ glucose |

**Statement.** Let a breakdown of $\mathrm{Glyc}_n$ remove $r$ residues by step P and $b$ residues by step G, where $r,b$ are nonnegative integers with $r+b\le n$. Its net reaction is

$$
\mathrm{Glyc}_{n}+r\,\mathrm P_{\mathrm i}+b\,\mathrm{H_2O}\longrightarrow\mathrm{Glyc}_{n-r-b}+r\,\text{glucose 1-phosphate}+b\,\text{glucose}.
$$

1. No nucleotide is used: the cost is zero. The phosphate of glucose 1-phosphate comes from inorganic phosphate, not from ATP.
2. Converting the products to glucose 6-phosphate, by phosphoglucomutase for glucose 1-phosphate and by hexokinase for glucose, costs $b$ ATP equivalents.
3. *Storage round trip.* If $r+b>0$, let $f=b/(r+b)$ be the fraction of released residues that came from branch points. Storing $r+b$ glucose 6-phosphate as residues, at one ATP equivalent each, and recovering them as glucose 6-phosphate costs $(r+b)(1+f)$ ATP equivalents, that is $1+f$ per residue. With branch points at about every tenth residue, $f\approx1/10$ and the cost is about $1.1$ per residue.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Cost of adding a glucosyl residue to glycogen](cost-of-adding-a-glucosyl-residue-to-glycogen.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Cost of adding a glucosyl residue to glycogen](cost-of-adding-a-glucosyl-residue-to-glycogen.md)

## Expansion

*Source status.* Steps P, T and G, the breakdown products glucose 1-phosphate and glucose, and the branch frequency are printed by the sources; the net reaction and the costs are ordinary sums of the listed steps and of the synthesis net reaction, computed here.

*Vector sum.* The net reaction is $r$ copies of P, $b$ copies of G and any number of copies of T, which is the zero vector on the reactant level. Consequence 2 adds $b$ hexokinase reactions, one ADP each, and $r$ phosphoglucomutase reactions in reverse, none. Consequence 3 adds $r+b$ copies of the synthesis net reaction from glucose 6-phosphate, one ADP each, to consequence 2, and divides by $r+b$.

*Consistency check.* Steps P and G are balanced in C, N, O, P and S and have $\sum_i\nu_ic_i=0$ for the reference species on the glycolysis and glycogen-synthesis pages.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.4.1.1, glycogen phosphorylase, $[(1\to4)\text{-}\alpha\text{-D-glucosyl}]_n+$ phosphate $=[(1\to4)\text{-}\alpha\text{-D-glucosyl}]_{n-1}+$ α-D-glucose 1-phosphate (created 1961, modified 2013); EC 3.2.1.33, amylo-α-1,6-glucosidase, hydrolysis of (1→6)-α-D-glucosidic branch linkages in glycogen phosphorylase limit dextrin (created 1965, modified 2000).
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.1 "Metabolism - Sugars", subsections on glycogen phosphorylase and "Glycogen debranching enzyme", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.01%3A_Metabolism_-_Sugars>: phosphorolysis, not hydrolysis, with phosphate not from ATP; transfer of a trisaccharide leaving a single glucose at the branch, which is hydrolyzed; breakdown products glucose 1-phosphate and glucose; glucose converted to glucose 6-phosphate by hexokinase or glucokinase.
- M. M. Adeva-Andany et al., *Glycogen metabolism in humans*, BBA Clinical 5 (2016) 85–100, <https://doi.org/10.1016/j.bbacli.2016.02.001>, Sections 3.1 and 3.1.2: phosphorylase stops four residues from a branch point, the transferase relocates three residues and the glucosidase hydrolyzes the α-1,6 bond liberating glucose; lysosomal breakdown by acid α-glucosidase as a separate route.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "What is glycogen?": α-1,6 branch points at every tenth residue.
