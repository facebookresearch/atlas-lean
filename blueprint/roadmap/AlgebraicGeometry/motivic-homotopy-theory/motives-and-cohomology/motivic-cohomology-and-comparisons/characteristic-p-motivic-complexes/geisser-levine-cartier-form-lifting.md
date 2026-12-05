# Geisser–Levine Cartier-form lifting

Let k be a perfect field of characteristic p, X=Spec(S^(-1)k[x1,...,xN]) an affine localization (including affine opens and the semilocal cube cases), and Y the closed hypersurface defined by f. Every section of nu_GL^q on Y extends to nu_GL^q on an etale neighborhood U→X with a chosen closed embedding Y→U over X. The construction can be semilocalized compatibly with the corresponding semilocalization of Y at finitely many chosen points.

## Proof sketch

Affineness supplies the global lifts of the differential forms and coefficients. Lift the form to omega=sum_I a_I dx_I on X. Naturality of inverse Cartier gives (1−C^(-1))omega=d chi+f eta+df wedge tau. Replace chi by chi+f tau to absorb the df term. Write d chi=sum_I b_I dx_I; the free basis dx_I gives a_I−a_I^p x_I^(p−1)−b_I=0 modulo f. Build the etale neighborhood with coefficient equations t_I−x_I^(p−1)t_I^p−b_I=0 and section t_I=a_I. On U the form sum_I t_I d(q*x)_I has inverse-Cartier defect exactly d(q*chi), so it lies in the kernel and restricts to the original form. Perfectness is stated because the absolute differential basis is used; general-field results use the independent prime-field/filtered-colimit reduction.

## Depends on

- [The Cartier-kernel nu sheaf](../classical-de-rham-witt/cartier-kernel-nu-sheaf.md)

## Proof depends on

- [Etale coefficient-equation neighborhoods](artin-schreier-coefficient-etale-neighborhood.md)
- [Absolute forms on localized polynomial algebras over a perfect field](../../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/perfect-base-localized-polynomial-form-basis.md)
- [Absolute differential forms of a hypersurface quotient](../../../../../RingTheory/algebras-and-differentials/differentials-and-infinitesimal-lifting/hypersurface-absolute-differential-quotient.md)

## Sources

- Geisser–Levine, “The K-theory of fields in characteristic p,” Inventiones Mathematicae 139 (2000), 459–493 — [source edition](https://doi.org/10.1007/s002220050014), § 2 pp. 463–464 inverse Cartier and nu kernel; Proposition 3.1 proof p. 468 (perfect/prime-field reduction); Proposition 7.2 full proof pp. 487–488.
