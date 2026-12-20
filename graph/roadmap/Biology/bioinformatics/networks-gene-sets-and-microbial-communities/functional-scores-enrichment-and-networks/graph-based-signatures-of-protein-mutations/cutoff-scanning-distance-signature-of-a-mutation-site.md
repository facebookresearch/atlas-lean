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

**The source's claims beyond the statement above.** Pires, Ascher and Blundell say that this matrix then yields distance patterns, condensed into a feature vector (Section 1.2). They describe the signatures as a compact encoding of the patterns of atomic distances around a residue, and say that although a mutation acts most directly by perturbing short-range interactions, such as making or breaking hydrogen bonds, the signatures of mCSM also cover long-range distance patterns (Section 2.1). They say that mCSM looks only at the surroundings of the residue in the wild-type protein, so that the method can be used even when no structure of the mutant is known (Section 2.1). They say that the twenty amino acids each get their own vector, whose positions count how often each pharmacophore occurs in the residue (Section 1.2). They point out that mCSM sets no explicit penalty (for burying a hydrophobic residue or exposing a polar one, say): the pharmacophore vector reflects how the mutation alters the residue's character and size, its effect is learned with no explicit threshold, and how accessible or how deep the residue is gets captured implicitly by the atomic distance patterns of mCSM (Section 2.1). They say that the cumulative distribution is split according to three atom classifications: a single class that does not distinguish atoms, a two-way split into polar and hydrophobic atoms, and the pharmacophoric classification of Pmapper, with eight categories: hydrophobic, positive, negative, hydrogen acceptor, hydrogen donor, aromatic, sulphur and neutral (Section 2.1). They say that the PMapper characteristics serving as atom pharmacophores fall into the same eight classes (Section 2.1). They say that, when they are known, the pH, temperature and other conditions of the measurements that gave the thermodynamic data are included in the signatures, as is the residue's relative solvent accessibility (Section 2.1). They say that every mutation thus turns into one signature vector on which predictive machine learning methods are trained and tested, for regression and for classification (Section 1.2).

## Sources

- D. E. Pires, D. B. Ascher, T. L. Blundell, "mCSM: predicting the effects of mutations in
  proteins using graph-based signatures", Bioinformatics 30 (2014) 335-342, Sections 1.2 and 2.1, "mCSM:
  graph-based signatures", and Algorithm 1, <https://doi.org/10.1093/bioinformatics/btt691>
  (PMC3904523).
