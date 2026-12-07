# Net reaction of heme synthesis from glycine and succinyl-CoA

Heme is made in eight enzyme steps from glycine and succinyl-CoA. Summing the steps gives $8$ succinyl-CoA $+\ 8$ glycine $+\ 4\,\mathrm{O_2}+$ iron(II) $\to$ heme $+\ 8$ CoA $+\ 14\,\mathrm{CO_2}+4\,\mathrm{NH_3}+10\,\mathrm{H_2O}+3\,\mathrm{H_2O_2}$. Of the 48 carbon atoms that come in, 34 stay in heme and 14 leave as carbon dioxide; of the 8 nitrogen atoms, 4 stay in heme and 4 leave as ammonia.

**Setting.** As for the [net reaction of glycolysis](../metabolism-and-bioenergetics/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged. Each step is printed by the IUBMB enzyme list; step 8 is printed there in the reverse direction and is used here in the direction of heme synthesis. Steps 6 and 8 are printed with two hydrogen ions each, consumed in step 6 and released in step 8, so they cancel and do not appear in the sum. Element counts use the uncharged molecular formulas in the table, from PubChem; heme here is protoheme (iron(II) protoporphyrin IX), $\mathrm{C_{34}H_{32}FeN_4O_4}$.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | 5-aminolevulinate synthase (EC 2.3.1.37) | succinyl-CoA $+$ glycine $\to$ 5-aminolevulinate $+$ CoA $+\ \mathrm{CO_2}$ |
| 2 | porphobilinogen synthase (EC 4.2.1.24) | 2 5-aminolevulinate $\to$ porphobilinogen $+\ 2\,\mathrm{H_2O}$ |
| 3 | hydroxymethylbilane synthase (EC 2.5.1.61) | 4 porphobilinogen $+\ \mathrm{H_2O}\to$ hydroxymethylbilane $+\ 4\,\mathrm{NH_3}$ |
| 4 | uroporphyrinogen-III synthase (EC 4.2.1.75) | hydroxymethylbilane $\to$ uroporphyrinogen III $+\ \mathrm{H_2O}$ |
| 5 | uroporphyrinogen decarboxylase (EC 4.1.1.37) | uroporphyrinogen III $\to$ coproporphyrinogen III $+\ 4\,\mathrm{CO_2}$ |
| 6 | coproporphyrinogen oxidase (EC 1.3.3.3) | coproporphyrinogen III $+\ \mathrm{O_2}\to$ protoporphyrinogen IX $+\ 2\,\mathrm{CO_2}+2\,\mathrm{H_2O}$ |
| 7 | protoporphyrinogen oxidase (EC 1.3.3.4) | protoporphyrinogen IX $+\ 3\,\mathrm{O_2}\to$ protoporphyrin IX $+\ 3\,\mathrm{H_2O_2}$ |
| 8 | protoporphyrin ferrochelatase (EC 4.98.1.1) | protoporphyrin IX $+$ iron(II) $\to$ heme |

| Compound | Formula |
| --- | --- |
| succinyl-CoA | $\mathrm{C_{25}H_{40}N_7O_{19}P_3S}$ |
| CoA | $\mathrm{C_{21}H_{36}N_7O_{16}P_3S}$ |
| glycine | $\mathrm{C_2H_5NO_2}$ |
| 5-aminolevulinate | $\mathrm{C_5H_9NO_3}$ |
| porphobilinogen | $\mathrm{C_{10}H_{14}N_2O_4}$ |
| hydroxymethylbilane | $\mathrm{C_{40}H_{46}N_4O_{17}}$ |
| uroporphyrinogen III | $\mathrm{C_{40}H_{44}N_4O_{16}}$ |
| coproporphyrinogen III | $\mathrm{C_{36}H_{44}N_4O_8}$ |
| protoporphyrinogen IX | $\mathrm{C_{34}H_{40}N_4O_4}$ |
| protoporphyrin IX | $\mathrm{C_{34}H_{34}N_4O_4}$ |

**Statement.**

1. Step 1 eight times, step 2 four times and steps 3–8 once each sum to

    $$
    8\,\text{succinyl-CoA}+8\,\text{glycine}+4\,\mathrm{O_2}+\mathrm{Fe}\longrightarrow\text{heme}+8\,\mathrm{CoA}+14\,\mathrm{CO_2}+4\,\mathrm{NH_3}+10\,\mathrm{H_2O}+3\,\mathrm{H_2O_2},
    $$

    with 5-aminolevulinate, porphobilinogen and the five tetrapyrrole intermediates cancelling.
2. With the formulas in the table, each of steps 1–7 as written in the table is balanced in every element, and the net reaction of item 1 is balanced in carbon, nitrogen, oxygen, phosphorus, sulfur and iron.
3. Carbon: $8\cdot4+8\cdot2=48$ carbon atoms come in beyond the CoA carrier, and $34+14=48$ leave, 34 in heme and 14 as $\mathrm{CO_2}$ (8 from step 1, 4 from step 5 and 2 from step 6). Nitrogen: 8 come in from glycine, 4 stay in heme and 4 leave as ammonia in step 3.

The page does not cover regulation, the iron supply, transport of intermediates between mitochondria and cytosol, or the energy cost of making succinyl-CoA and glycine.

## Context

Heme supply for hemoproteins. The second source describes heme synthesis as eight steps between the mitochondria and cytosol: condensation of succinyl-CoA and glycine to 5-aminolevulinate by ALAS, conversion of two molecules of 5-aminolevulinate into porphobilinogen in the cytosol, conversion of four molecules of porphobilinogen into hydroxymethylbilane, and insertion of ferrous iron into protoporphyrin IX by ferrochelatase as the last step, with ALAS1, coproporphyrinogen oxidase, protoporphyrinogen oxidase and ferrochelatase in mitochondria and the other four enzymes in the cytosol. The sums and element counts are computed here from the listed steps and formulas.

## Depends on

- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Item 1.* Eight runs of step 1 make eight 5-aminolevulinate and release eight CoA and eight $\mathrm{CO_2}$. Four runs of step 2 use them and make four porphobilinogen and eight water. Step 3 uses the four porphobilinogen and one water and releases four ammonia. Steps 4–8 each use the product of the step before: step 4 returns one water, step 5 releases four $\mathrm{CO_2}$, step 6 uses one $\mathrm{O_2}$ and releases two $\mathrm{CO_2}$ and two water, step 7 uses three $\mathrm{O_2}$ and releases three $\mathrm{H_2O_2}$, and step 8 uses iron. Water: $8-1+1+2=10$ made; $\mathrm{CO_2}$: $8+4+2=14$; $\mathrm{O_2}$: $1+3=4$.

*Item 2.* For each step, add the formulas on each side with their coefficients. For example, step 5: $\mathrm{C_{40}H_{44}N_4O_{16}}=\mathrm{C_{36}H_{44}N_4O_8}+4\,\mathrm{CO_2}$; step 6: $\mathrm{C_{36}H_{44}N_4O_8}+\mathrm{O_2}=\mathrm{C_{34}H_{40}N_4O_4}+2\,\mathrm{CO_2}+2\,\mathrm{H_2O}$. For the net reaction, the left side has $8(\mathrm{C_{25}N_7O_{19}P_3S})+8(\mathrm{C_2NO_2})+\mathrm{O_8}+\mathrm{Fe}$, that is $\mathrm{C_{216}N_{64}O_{176}P_{24}S_8Fe}$ ignoring hydrogen, and the right side has $\mathrm{C_{34}N_4O_4Fe}+8(\mathrm{C_{21}N_7O_{16}P_3S})+\mathrm{C_{14}O_{28}}+\mathrm N_4+\mathrm O_{10}+\mathrm O_6$, also $\mathrm{C_{216}N_{64}O_{176}P_{24}S_8Fe}$. Hydrogen is not counted, since under the convention of the setting hydrogen ions are left out.

*Item 3.* Succinyl-CoA has four more carbon atoms than CoA, and glycine has two, so $8\cdot4+8\cdot2=48$. Heme has 34 and item 1 releases 14 $\mathrm{CO_2}$. Each glycine carries one nitrogen; heme has four and step 3 releases four ammonia.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 2.3.1.37, 5-aminolevulinate synthase, succinyl-CoA $+$ glycine $=$ 5-aminolevulinate $+$ CoA $+\ \mathrm{CO_2}$, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/37.html>; EC 4.2.1.24, porphobilinogen synthase, 2 5-aminolevulinate $=$ porphobilinogen $+\ 2\,\mathrm{H_2O}$, <https://iubmb.qmul.ac.uk/enzyme/EC4/2/1/24.html>; EC 2.5.1.61, hydroxymethylbilane synthase, 4 porphobilinogen $+\ \mathrm{H_2O}=$ hydroxymethylbilane $+\ 4\,\mathrm{NH_3}$, <https://iubmb.qmul.ac.uk/enzyme/EC2/5/1/61.html>; EC 4.2.1.75, uroporphyrinogen-III synthase, hydroxymethylbilane $=$ uroporphyrinogen III $+\ \mathrm{H_2O}$, <https://iubmb.qmul.ac.uk/enzyme/EC4/2/1/75.html>; EC 4.1.1.37, uroporphyrinogen decarboxylase, uroporphyrinogen III $=$ coproporphyrinogen III $+\ 4\,\mathrm{CO_2}$, <https://iubmb.qmul.ac.uk/enzyme/EC4/1/1/37.html>; EC 1.3.3.3, coproporphyrinogen oxidase, coproporphyrinogen III $+\ \mathrm{O_2}+2\,\mathrm H^+=$ protoporphyrinogen-IX $+\ 2\,\mathrm{CO_2}+2\,\mathrm{H_2O}$, <https://iubmb.qmul.ac.uk/enzyme/EC1/3/3/3.html>; EC 1.3.3.4, protoporphyrinogen oxidase, protoporphyrinogen IX $+\ 3\,\mathrm{O_2}=$ protoporphyrin IX $+\ 3\,\mathrm{H_2O_2}$, <https://iubmb.qmul.ac.uk/enzyme/EC1/3/3/4.html>; EC 4.98.1.1, protoporphyrin ferrochelatase, protoheme $+\ 2\,\mathrm H^+=$ protoporphyrin $+\ \mathrm{Fe^{2+}}$, <https://iubmb.qmul.ac.uk/enzyme/EC4/98/1/1.html>.
- L. S. Dunaway, S. A. Loeb, S. Petrillo, E. Tolosano and B. E. Isakson, *Heme metabolism in nonerythroid cells*, J. Biol. Chem. 300(4) (2024) 107132, <https://doi.org/10.1016/j.jbc.2024.107132>, section "Heme biosynthetic pathway" and its figure.
- PubChem compound records, National Library of Medicine, molecular formulas: succinyl-CoA (CID 92133), coenzyme A (CID 87642), glycine (CID 750), 5-aminolevulinic acid (CID 137), porphobilinogen (CID 1021), hydroxymethylbilane (CID 788), uroporphyrinogen III (CID 1179), coproporphyrinogen III (CID 321), protoporphyrinogen IX (CID 121893), protoporphyrin IX (CID 4971), protoheme (CID 26945), <https://pubchem.ncbi.nlm.nih.gov/>.
