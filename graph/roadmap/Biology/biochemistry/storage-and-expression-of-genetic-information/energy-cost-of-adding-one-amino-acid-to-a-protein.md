# Energy cost of adding one amino acid to a protein

Adding one amino acid to a growing protein chain breaks four high-energy phosphate bonds: two from one ATP, which charges the transfer RNA and leaves pyrophosphate that is then split, and one from each of two GTP, used to bring the charged transfer RNA to the ribosome and to move the ribosome along. In ATP equivalents the cost is also four.

**Setting.** The boundary is one elongation cycle of protein synthesis: charging one transfer RNA with its amino acid, and adding that amino acid to the chain on the ribosome. Initiation, termination and anything else are outside the boundary. Reactants are written without hydrogen ions or charge. The steps that use phosphate-bond energy are those the sources give:

| Step | Enzyme or factor | Reaction |
| --- | --- | --- |
| 1 | aminoacyl-tRNA ligase (aminoacyl-tRNA synthetase), EC 6.1.1 | ATP $+$ amino acid $+$ tRNA $\to$ AMP $+\ \mathrm{PP_i}+$ aminoacyl-tRNA |
| 2 | inorganic diphosphatase (EC 3.6.1.1) | $\mathrm{PP_i}+\mathrm{H_2O}\to2\,\mathrm P_{\mathrm i}$ |
| 3 | protein-synthesizing GTPase (EC 3.6.5.3) acting as EF-Tu or EF-1α: binding of the aminoacyl-tRNA to the A site | $\mathrm{GTP}+\mathrm{H_2O}\to\mathrm{GDP}+\mathrm P_{\mathrm i}$ |
| 4 | protein-synthesizing GTPase (EC 3.6.5.3) acting as EF-G or EF-2: translocation | $\mathrm{GTP}+\mathrm{H_2O}\to\mathrm{GDP}+\mathrm P_{\mathrm i}$ |

**Statement.**

1. *Bonds.* Steps 1–4 break four phosphoanhydride bonds per amino acid added: one in step 1 (ATP to AMP and pyrophosphate), one in step 2, and one in each of steps 3 and 4.
2. *ATP equivalents.* Under [ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md) (ATP to AMP counts two, pyrophosphate hydrolysis counts zero, each GTP counts one), the cost is $2+0+1+1=4$ ATP equivalents per amino acid added.
3. For a chain of $n$ amino acids, elongation inside this boundary costs $4n$ by either count, since each amino acid goes through steps 1–4 once. This excludes the extra cost of initiation and termination.

## Context

Undergraduate biochemistry. The two counts agree here, though they are different counts: the bond count gives the pyrophosphate split its own bond, while the ATP-equivalent count gives it zero and instead counts ATP to AMP as two. The source notes that initiation in eukaryotes needs more ATP and GTP and that termination needs one more GTP in both eukaryotes and prokaryotes; those are outside item 3.

## Depends on

- [ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Proof depends on

- [ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Expansion

Item 1 counts the nucleoside triphosphate and pyrophosphate bonds cleaved in the table. Item 2 applies the conventions of the bookkeeping page to the same table: one AMP formed (two), one pyrophosphate hydrolysed (zero), two GTP to GDP (one each). Item 3 multiplies by $n$.

Step 1 is printed by the IUBMB list for each amino acid separately, under EC 6.1.1.1 to EC 6.1.1.x; for example EC 6.1.1.1, tyrosine–tRNA ligase, ATP $+$ L-tyrosine $+\ \mathrm{tRNA^{Tyr}}=$ AMP $+$ diphosphate $+$ L-tyrosyl-$\mathrm{tRNA^{Tyr}}$. The table writes the general form.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 32, "Protein Synthesis", Section III.F, "Energy sources": four high-energy bonds are cleaved to add one amino acid to the growing chain, two from ATP in the aminoacyl-tRNA synthetase reaction (one in the removal of pyrophosphate and one in its hydrolysis to two phosphate by pyrophosphatase) and two from GTP (one for binding the aminoacyl-tRNA to the A site and one for translocation); more ATP and GTP are needed for initiation in eukaryotes, and one more GTP for termination in eukaryotes and prokaryotes.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.1.1.1, tyrosine–tRNA ligase (ATP $+$ L-tyrosine $+\ \mathrm{tRNA^{Tyr}}=$ AMP $+$ diphosphate $+$ L-tyrosyl-$\mathrm{tRNA^{Tyr}}$), with the other aminoacyl-tRNA ligases under EC 6.1.1; EC 3.6.1.1, inorganic diphosphatase (diphosphate $+\ \mathrm{H_2O}=$ 2 phosphate); EC 3.6.5.3, protein-synthesizing GTPase (GTP $+\ \mathrm{H_2O}=$ GDP $+$ phosphate; EF-Tu and EF-1α catalyse binding of aminoacyl-tRNA to the ribosomal A site, and EF-G and EF-2 catalyse translocation of peptidyl-tRNA from the A site to the P site).
