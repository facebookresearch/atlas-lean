# Transamination of alanine and aspartate with 2-oxoglutarate

Alanine transaminase and aspartate transaminase each move the amino group of an amino acid onto 2-oxoglutarate, giving glutamate and the 2-oxo acid of the original amino acid. Both reactions are balanced with no other reactant, and adding one to the reverse of the other moves an amino group between pyruvate and oxaloacetate, with glutamate and 2-oxoglutarate cancelling.

**Setting.** As for the [net reaction of glycolysis](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): reactants are biochemical reactants at specified pH, written without hydrogen ions or charge. All amino acids are the L-forms. 2-Oxoglutarate is the α-ketoglutarate of the [citric acid cycle page](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-the-citric-acid-cycle.md). The two reactions are those printed under EC 2.6.1.2 and EC 2.6.1.1, each taken once. The enzyme list writes them with an equals sign, and the page reads that as reversible, so a reaction may be added in either direction in the bookkeeping below.

| Label | Enzyme | Reaction |
| --- | --- | --- |
| T1 | alanine transaminase (EC 2.6.1.2) | alanine $+$ 2-oxoglutarate $\to$ pyruvate $+$ glutamate |
| T2 | aspartate transaminase (EC 2.6.1.1) | aspartate $+$ 2-oxoglutarate $\to$ oxaloacetate $+$ glutamate |

**Statement.**

1. T1 and T2 are balanced in C, H, N and O and in the charge condition of the apparent equilibrium constant, as written.
2. Neither reaction has water, ATP, a nicotinamide carrier or any other reactant besides the four listed. The pyridoxal-phosphate group that the enzyme list gives for both enzymes is part of the enzyme and does not appear in either reaction.
3. In each reaction the only nitrogen atom on the left is the amino nitrogen of the amino acid, and the only nitrogen atom on the right is the amino nitrogen of glutamate. The carbon counts pair up: 3 carbons in alanine and pyruvate, 4 in aspartate and oxaloacetate, 5 in 2-oxoglutarate and glutamate.
4. T2 plus the reverse of T1 is

    $$
    \text{aspartate}+\text{pyruvate}\longrightarrow\text{oxaloacetate}+\text{alanine}.
    $$

    Glutamate and 2-oxoglutarate cancel, so in this sum they are only the carrier of the amino group between the two steps.

## Context

Amino-acid catabolism. The enzyme list prints both reactions and says that each enzyme is a pyridoxal-phosphate protein. A free online biochemistry book describes transamination as a hand-off of nitrogen from one molecule to another and says that 2-oxoglutarate is readily converted to glutamate in transamination reactions. The page records the stoichiometry only. It does not say in which direction either reaction runs in a cell, gives no equilibrium constants, and does not describe the enzyme mechanism, the tissues that hold the enzymes or the use of their activities as markers. Aspartate is the amino donor at the argininosuccinate step of the [urea cycle](../nitrogen-metabolism/net-reaction-of-the-urea-cycle.md). Items 1–4 are computed here from the printed reactions; they are not quoted from the sources.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* The enzyme list prints T1 as L-alanine $+$ 2-oxoglutarate $=$ pyruvate $+$ L-glutamate and T2 as L-aspartate $+$ 2-oxoglutarate $=$ oxaloacetate $+$ L-glutamate, and prints no water or other reactant. Item 4 is the ordinary sum of T2 and the reverse of T1, computed here.

*Vector sum.* Write each reaction as a vector over the named reactants, positive on products. In T2 plus the reverse of T1, glutamate is formed once by T2 and used once by the reverse of T1, and 2-oxoglutarate is used once by T2 and formed once by the reverse of T1. The vector of the sum is $-1$ on aspartate and on pyruvate and $+1$ on oxaloacetate and on alanine.

*Consistency check.* Each reaction, and so the sum in item 4, is balanced in C, H, N and O and satisfies $\sum_i\nu_ic_i=0$ with $c=z-N_{\mathrm H}$ for the Mg-free reference species (2-oxoglutarate $\mathrm{C_5H_4O_5^{2-}}$ ($c=-6$) and oxaloacetate $\mathrm{C_4H_2O_5^{2-}}$ ($c=-4$) as on the citric-acid-cycle page, pyruvate $\mathrm{C_3H_3O_3^{-}}$ ($c=-4$) as on the glycolysis page, aspartate $\mathrm{C_4H_6NO_4^{-}}$ ($c=-7$) as on the urea-cycle page) and these two, written here from their structures: alanine, the zwitterion $\mathrm{C_3H_7NO_2}$ ($c=-7$), and glutamate $\mathrm{C_5H_8NO_4^{-}}$ ($c=-9$). For T1, $-7-6=-13=-4-9$; for T2, $-7-6=-13=-4-9$; for the sum in item 4, $-7-4=-11=-4-7$. Hydrogen balances as well, since $7+4=3+8=11$ for T1, $6+4=2+8=10$ for T2 and $6+3=2+7=9$ for the sum.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.6.1.2, alanine transaminase, L-alanine $+$ 2-oxoglutarate $=$ pyruvate $+$ L-glutamate, a pyridoxal-phosphate protein (created 1961); EC 2.6.1.1, aspartate transaminase, L-aspartate $+$ 2-oxoglutarate $=$ oxaloacetate $+$ L-glutamate, a pyridoxal-phosphate protein (created 1961, modified 1976).
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.5 "Amino Acids and the Urea Cycle", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.05%3A_Amino_Acids_and_the_Urea_Cycle>, subsections "Transamination" and "α-ketoglutarate family": nitrogen handed from one molecule to another in transamination, and 2-oxoglutarate readily converted to glutamate by transamination (page last modified 21 March 2024).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 19, "Amino Acids: Nitrogen Disposal", Section IV.A, "Transamination".
