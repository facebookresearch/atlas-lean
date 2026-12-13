# Cutoff-scanning distance signature of a mutation site

Let a protein structure be given, together with a point mutation of residue $r$ from the wild-type
amino acid to a mutant amino acid. For the distance scan, let $L$ be a set of atom classes and $\ell$ a labelling that
assigns a class to each atom.

1. **Environment.** Let $A$ be the set of atoms within distance $\rho$ of the geometric centre of the
   wild-type residue $r$ (the mean of the positions of its atoms), and let $d(x, y)$ be the Euclidean distance between atoms $x, y \in A$.
2. **Contact graphs.** For a cutoff $\delta > 0$, let $G_\delta$ be the graph on $A$ with an edge
   between $x \ne y$ when $d(x, y) \le \delta$.
3. **Cutoff scan.** For the cutoffs $\delta_k = D_{\min} + k D_{\mathrm{step}}$, $0 \le k < K$, where
   $D_{\min} > 0$ and $D_{\mathrm{step}} > 0$, and for each unordered pair of classes $\{u, v\}$ in $L$
   ($u = v$ allowed), record the number of edges of $G_{\delta_k}$ joining an atom of class $u$ to an
   atom of class $v$,

    $$c_{\{u,v\}}(\delta) = \#\bigl\{\{x, y\} \subseteq A : x \ne y,\ d(x, y) \le \delta,\
    \{\ell(x), \ell(y)\} = \{u, v\}\bigr\}.$$

    As a function of $\delta$ this is the cumulative distribution of interatomic distances by class pair.
4. **Pharmacophore change.** Let $P$ be a set of pharmacophore types, an alphabet fixed independently of the
   scan classes $L$, with each wild-type and each mutant atom assigned a type in $P$. For a given set $W$
   of wild-type atoms contained in $r$ and a finite set $M$ of mutant atoms, let
   $p^{\mathrm{wt}}, p^{\mathrm{mt}} \in \mathbb{N}^{P}$ count, for each type, the atoms of that type in
   $W$ and in $M$, and append $p^{\mathrm{change}} = p^{\mathrm{mt}} - p^{\mathrm{wt}}$.

The signature of the mutation is the concatenation of all $c_{\{u,v\}}(\delta_k)$, the vector
$p^{\mathrm{change}}$ and the real value of each supplied measurement among pH, temperature and the
relative solvent accessibility of the residue; a measurement that is not supplied has no entry.

## Remarks

**The source's claims beyond the statement above.** Pires, Ascher and Blundell write: "From this matrix, distance patterns are then extracted and summarized as a feature vector" (Section 1.2). They write: "to encode and concisely summarize atomic-distance patterns in the vicinity of a residue" and "Even though interference with short-distance interactions (e.g. the creation or disruption of hydrogen bonds) is the most direct effect of mutations, mCSM signatures also take into account long-range distance patterns" (Section 2.1). They write: "mCSM considers only the residue environment in the wild-type protein. In this way, our method is applicable even when no mutant structures are available." (Section 2.1). They write: "Each one of the 20 amino acid residues is represented by a different vector, where each position denotes the frequency of a certain pharmacophore in that residue." (Section 1.2). They write: "It is important to note that mCSM does not define any explicit penalties, for instance when burying hydrophobic or exposing polar residues. The pharmacophore vector is used to reflect the changes in residue character and size due to the mutation, and its impact is learned without the definition of an explicit threshold. On the other hand, the perception of residue accessibility or residue depth is implicitly obtained by mCSM atomic distance patterns." (Section 2.1). They write: "we use three types of atom classification to segment the cumulative distribution: one class (no distinction between atoms), a binary classification (atoms labelled as polar or hydrophobic) and using the Pmapper pharmacophoric classification, which classifies atoms into eight possible categories: hydrophobic, positive, negative, hydrogen acceptor, hydrogen donor, aromatic, sulphur and neutral." (Section 2.1). They write: "The atom pharmacophores are characteristics described by PMapper and belong to eight possible classes: hydrophobic, positive, negative, hydrogen acceptor, hydrogen donor, aromatic, sulphur and neutral." (Section 2.1). They write: "The experimental conditions, in which the thermodynamic data, such as pH and temperature are collected, are also appended to the signatures when available. Relative solvent accessibility of the residue is also included." (Section 2.1). They write: "Thus, each mutation is represented as a signature vector that is used to train and test predictive machine learning methods in regression and classification tasks." (Section 1.2).

## Sources

- D. E. Pires, D. B. Ascher, T. L. Blundell, "mCSM: predicting the effects of mutations in
  proteins using graph-based signatures", Bioinformatics 30 (2014) 335-342, Sections 1.2 and 2.1, "mCSM:
  graph-based signatures", and Algorithm 1, <https://doi.org/10.1093/bioinformatics/btt691>
  (PMC3904523).
