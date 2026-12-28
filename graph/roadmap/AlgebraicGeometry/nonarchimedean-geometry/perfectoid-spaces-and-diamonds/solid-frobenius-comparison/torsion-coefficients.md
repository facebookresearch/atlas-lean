# Torsion Coefficients

Let $p$ be a prime, $(A, A^+)$ a perfectoid pair with chosen tilting data
(`AffineUntilting`), and $\pi \in A^+$ a pseudouniformizer, that is, a topologically nilpotent
element that is invertible in $A$; assume that $\pi$ divides $p$ in $A^+$. This constructs solid
almost coefficients for the ring $R = A^+/\pi$ with its quotient topology (`TorsionModel`):

* the derived restrictions of scalars from condensed $R$-modules to condensed modules over
  $\mathbb{Z}$ and, for every $a \in R$, over $\mathbb{Z}[T]$ through $T \mapsto a$;
* a reflection, compatible with shifts, of the derived category of condensed $R$-modules onto the
  objects whose restrictions are derived $\mathbb{Z}$-solid and derived $\mathbb{Z}[T]$-solid;
* a small DG category $\mathcal{C}$ over $R$ with a quasi-fully faithful functor to K-injective
  complexes of condensed $R$-modules, whose image consists, up to quasi-isomorphism, of the objects
  generated under shifts, cones and retracts by the reflections of the free modules on profinite
  sets, with no further completion;
* the ideal $I$ of topologically nilpotent elements of $A^+$, which is idempotent, flat and, if
  $A \ne 0$, nonzero;
* a DG functor $L$ from the cofibrant right DG modules over $\mathcal{C}$ to the almost local ones,
  those to which every cofibrant module with cohomology killed by $IR$ has an acyclic Hom complex,
  with natural maps $X \to LX$ whose cones have cohomology killed by $IR$.
