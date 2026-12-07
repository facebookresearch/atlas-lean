# Cutoff-scanning distance signature of a mutation site

Let a protein structure be given, together with a point mutation of residue $r$ from the wild-type
amino acid to a mutant amino acid. For the distance scan, let $L$ be a finite set of atom classes and $\ell$ a labelling that
assigns a class to each atom. The source uses three classifications: a single class; polar versus
hydrophobic; and eight pharmacophore classes (hydrophobic, positive, negative, hydrogen acceptor,
hydrogen donor, aromatic, sulphur, neutral).

1. **Environment.** Let $A$ be the set of atoms within distance $\rho$ of the geometric centre of the
   wild-type residue $r$, and let $d(x, y)$ be the Euclidean distance between atoms $x, y \in A$.
2. **Contact graphs.** For a cutoff $\delta > 0$, let $G_\delta$ be the graph on $A$ with an edge
   between $x \ne y$ when $d(x, y) \le \delta$.
3. **Cutoff scan.** For cutoffs $\delta = D_{\min}, D_{\min} + D_{\mathrm{step}}, \dots, D_{\max}$ and
   for each unordered pair of classes $\{u, v\} \subseteq L$, record the number of edges of $G_\delta$
   joining an atom of class $u$ to an atom of class $v$,

$$c_{\{u,v\}}(\delta) = \#\bigl\{\{x, y\} \subseteq A : x \ne y,\ d(x, y) \le \delta,\
\{\ell(x), \ell(y)\} = \{u, v\}\bigr\}.$$

   As a function of $\delta$ this is the cumulative distribution of interatomic distances by class pair.
4. **Pharmacophore change.** Let $P$ be the set of the eight pharmacophore types (hydrophobic, positive,
   negative, hydrogen acceptor, hydrogen donor, aromatic, sulphur, neutral), an alphabet fixed independently of the
   scan classes $L$, with each atom assigned a type in $P$. Let $p^{\mathrm{wt}}, p^{\mathrm{mt}} \in \mathbb{N}^{P}$
   count, for each type, the atoms of that type in the wild-type and mutant residue, and append
   $p^{\mathrm{change}} = p^{\mathrm{mt}} - p^{\mathrm{wt}}$.

The signature of the mutation is the concatenation of all $c_{\{u,v\}}(\delta)$, the vector
$p^{\mathrm{change}}$ and, when available, experimental conditions (pH, temperature) and the relative
solvent accessibility of the residue. It is used as the feature vector of supervised regression or
classification models of the change in folding free energy or binding affinity.

## Remarks

The cutoff scan summarises the distance matrix of the environment: "From this matrix, distance patterns are then extracted and summarized as a feature vector" (Section 1.2). The source's aim is "to encode and concisely summarize atomic-distance patterns in the vicinity of a residue", long-range ones included: "Even though interference with short-distance interactions (e.g. the creation or disruption of hydrogen bonds) is the most direct effect of mutations, mCSM signatures also take into account long-range distance patterns" (Section 2.1). Only the wild-type structure is used: "mCSM considers only the residue environment in the wild-type protein. In this way, our method is applicable even when no mutant structures are available." (Section 2.1). The pharmacophore count is per residue: "Each one of the 20 amino acid residues is represented by a different vector, where each position denotes the frequency of a certain pharmacophore in that residue." (Section 1.2). On penalties and burial: "It is important to note that mCSM does not define any explicit penalties, for instance when burying hydrophobic or exposing polar residues. The pharmacophore vector is used to reflect the changes in residue character and size due to the mutation, and its impact is learned without the definition of an explicit threshold. On the other hand, the perception of residue accessibility or residue depth is implicitly obtained by mCSM atomic distance patterns." (Section 2.1).

## Sources

- D. E. Pires, D. B. Ascher, T. L. Blundell, "mCSM: predicting the effects of mutations in
  proteins using graph-based signatures", Bioinformatics 30 (2014) 335-342, Sections 1.2 and 2.1, "mCSM:
  graph-based signatures", and Algorithm 1, <https://doi.org/10.1093/bioinformatics/btt691>
  (PMC3904523).
