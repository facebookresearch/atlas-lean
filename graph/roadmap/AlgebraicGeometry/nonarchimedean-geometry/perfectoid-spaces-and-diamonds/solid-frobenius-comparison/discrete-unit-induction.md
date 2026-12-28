# Discrete Unit Induction

Let $p$ be a prime, $(A, A^+)$ a perfectoid pair with chosen tilting data
(`AffineUntilting`), and $\pi \in A^+$ a pseudouniformizer, that is, a topologically nilpotent
element that is invertible in $A$; assume that $\pi$ divides $p$ in $A^+$. Let $M$ be solid
almost coefficients for the ring $R = A^+/\pi$ (`TorsionModel`), and let $\mathcal{C}$ be its small
DG category over $R$, whose objects realize the complexes of condensed $R$-modules generated under
shifts, cones and retracts by the solid reflections of the free modules on profinite sets. This
constructs the induction of discrete $R$-modules to $M$ (`UnitInductionModel`):

* an object $u$ of $\mathcal{C}$ that realizes the condensed module $R$ in degree $0$;
* a DG functor to $\mathcal{C}$ from the DG category with one object and endomorphism ring $R$,
  which sends that object to $u$ and every $a \in R$ to $a \cdot \mathrm{id}_u$;
* the restriction of right DG modules along this functor;
* its left adjoint on cofibrant modules, the extension of scalars, with the adjunction given by
  natural isomorphisms of Hom complexes.
