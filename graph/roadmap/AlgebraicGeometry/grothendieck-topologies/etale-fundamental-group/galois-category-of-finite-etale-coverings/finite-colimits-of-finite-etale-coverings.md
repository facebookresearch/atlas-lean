# Finite colimits of finite étale coverings

Let $X$ be a scheme. The category $\mathrm{F\acute{E}t}_X$ of finite étale morphisms $Y \to X$ has
all finite colimits, and the functors from $\mathrm{F\acute{E}t}_X$ to schemes and to schemes over
$X$ preserve them. In particular:

1. (Coequalizers.) For morphisms $a, b \colon Z \to Y$ of $\mathrm{F\acute{E}t}_X$, write
   $Y = \underline{\operatorname{Spec}}_X(\mathcal{B})$ and
   $Z = \underline{\operatorname{Spec}}_X(\mathcal{C})$ for finite locally free
   $\mathcal{O}_X$-algebras $\mathcal{B}$ and $\mathcal{C}$. Then
   $\underline{\operatorname{Spec}}_X(\mathcal{A}) \to X$, for $\mathcal{A}$ the equalizer of
   $a^\sharp, b^\sharp \colon \mathcal{B} \to \mathcal{C}$, is finite étale and is the coequalizer of
   $a$ and $b$, in $\mathrm{F\acute{E}t}_X$ and in schemes.
2. (Quotients by finite groups.) For an object $Y$ and a finite group $G$ of automorphisms of $Y$ in
   $\mathrm{F\acute{E}t}_X$, the quotient $Y/G$, the colimit of the diagram of the elements of $G$
   acting on $Y$, exists in $\mathrm{F\acute{E}t}_X$.

Étale-locally on $X$, after splitting $Y$ and $Z$ into finite disjoint unions of copies of the base,
a coequalizer is the coequalizer of the corresponding maps of finite index sets, so $\mathcal{A}$ is
étale-locally a finite product of copies of the structure sheaf.

## Depends on

- [Finite Étale Over](../../../not-yet-classified/etale-fibre-frobenius/finite-etale-over.md), for
  the category $\mathrm{F\acute{E}t}_X$
- [Finite coproducts of finite étale coverings](finite-coproducts-of-finite-etale-coverings.md),
  for the finite coproducts

## Proof depends on

- [Finite étale coverings are étale-locally split](finite-etale-coverings-are-etale-locally-split.md),
  to compute the coequalizer étale-locally

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.2 (Tag 0BN9), the finite colimits and their proof, and Remark 58.5.3 (Tag 0BNA), item 1
  (the functors to schemes and to schemes over $X$ commute with finite colimits).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé V, §4, axiom (G 2), p. 98 (finite
  sums and quotients by finite groups of automorphisms).
