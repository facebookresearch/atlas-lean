# RNA design extension is NP-complete in the Watson–Crick model

This page is about the computational complexity of designing an RNA sequence that folds uniquely into a given pseudoknot-free secondary structure. It uses the Watson–Crick energy model, and the bases at some positions are prescribed in advance.

**Setting.** An RNA sequence is a word over $\{A,C,G,U\}$; a pseudoknot-free secondary structure of length $n$ is a well-parenthesized word over $\{(,),\cdot\}$, matching parentheses being paired bases. In the **Watson–Crick energy model**, a sequence folds into the structures that maximize the number of nested pairs, where only complementary pairs $A$–$U$ and $C$–$G$ may pair. A target structure $S$ is **designable** if some sequence has $S$ as its unique optimal structure. **RNA Design Extension**: given $S$ and a partial labeling prescribing the bases at some positions (the constraints used by design software and by the EteRNA project), decide whether the labeling extends to a sequence whose unique optimal fold is $S$.

**Theorem.** RNA Design Extension is NP-complete.

By contrast, predicting the optimal pseudoknot-free fold of a given sequence takes cubic time (and truly subcubic time is possible), so with base constraints design is strictly harder than prediction unless $\mathrm{P}=\mathrm{NP}$; the complexity of unconstrained design in this model was a long-standing open question.

## Expansion

Membership in NP: given a candidate sequence, checking that $S$ is its unique maximum-pairing fold is a polynomial dynamic program. Hardness is a reduction from a variant of 3-SAT built from arches of parentheses of different widths and a linear order interleaving variable and clause gadgets; the prescribed bases force the gadgets, and a rematching strategy increases the number of pairs exactly when the three literals of some clause are all false, so $S$ is the unique optimum iff the formula is satisfiable.

## Sources

- Édouard Bonnet, Paweł Rzążewski and Florian Sikora, "Designing RNA Secondary Structures is Hard", arXiv:1710.11513 (2017), Section 3 (Hardness of RNA Design Extension), main theorem, <https://doi.org/10.48550/arXiv.1710.11513>.
