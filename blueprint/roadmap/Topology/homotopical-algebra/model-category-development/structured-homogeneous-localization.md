# Localization of structured algebra at homotopy classes

Develop the published homogeneous-coefficient localization over a commutative S-algebra R. Retain the homogeneous family S⊂π_*R, its suspended module action maps and the actual structured algebra units. The module telescope and relative-smash comparison and the cell associative/commutative algebra localization have the hypotheses below.

## Depends on

- [Derived mapping objects and stable invariants](derived-mappings.md)
- [A concrete E-infinity operad and algebra model](concrete-e-infinity.md)
- [Replacement preserving algebraic structure](structured-replacements.md)
- [Relative tensor, Hom and change of scalars](relative-modules-scalars.md)
- [Structured algebra under monoidal Quillen comparison](structured-quillen-transport.md)
- [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md)
- [Localization and stabilization comparison](localization-stabilization.md)
- [Coherent change of indexing and base](indexed-base-change.md)
- [Iterated stabilization and independent shifts](iterated-stabilization.md)

## Expansion

- **18.1** Construct homogeneous R-module localization and cell associative or commutative R-algebra localization under the published commutative-coefficient hypotheses below.

- **18.2** State the derived module-category universal property and the structured homotopy-extension property, retaining the original localization units.

- **18.3** Identify the underlying localized module by its suspended-action telescope and the relative derived smash with R[S⁻¹].

- **18.4** Compute graded homotopy-group localization and iterated/order comparisons with their stated locality and commutativity conditions. Keep the general E1/Ore and full structured mapping-space extensions distinct from these results.

- **18.5** Compare with monoidal localizations and base change only under their corresponding preservation and localization hypotheses.

## Homogeneous R-module localization

Let R be a commutative S-algebra and S a set of homogeneous elements of π_*R. Work with derived R-modules, using the specified cell/sphere module replacements where required. For a module M, construct M[S⁻¹] from the suspended action maps by a cofinal telescope as in EKMM V Definition 1.12. The countability convention there is for notation; the set-indexed version retains the corresponding cofinal filtered construction.

For an R-module N on which every s∈S acts invertibly, the unit M→M[S⁻¹] induces a bijection on maps in the derived R-module category. Its homotopy groups are (π_*M)[S⁻¹]. There is a natural weak equivalence

R[S⁻¹] ∧ᴸ_R M ≃ M[S⁻¹].

Retain order independence and the iterated-localization comparison for S∪T. This is Bousfield localization at R[S⁻¹] and is the stated smashing localization.

## Cell structured algebra localization

Now require R to be a q-cofibrant commutative S-algebra. Choose a cell R-module representative E of R[S⁻¹]. For a cell associative R-algebra A, EKMM VIII Theorem 2.1 constructs A→A_E as inclusion of a subcomplex in a cell R-algebra. For a cell commutative R-algebra, Theorem 2.2 gives the commutative construction.

The unit is an E-equivalence and its target is E-local as an R-module. An R-algebra map from A into an E-local R-algebra B extends across the unit, uniquely up to homotopy through R-algebra maps. In the commutative case retain commutative R-algebra maps and homotopies. Its underlying derived R-module is the homogeneous module localization, hence has the preceding relative-smash/telescope description. This commutative cell construction retains the associated E-infinity structure.

Use the actual topological model-category mapping objects from EKMM VII Definition 4.2 and Corollaries 4.8 and 4.10. A full derived structured mapping-space theorem requires a parameterized fibre/function-complex proof; the cited VIII theorem states the homotopy-extension property. General E-localization is not automatically smashing: EKMM VIII Theorems 3.3–3.4 and Corollary 3.5 retain the extra locality condition when needed.

## Source scope

These published criteria concern ordinary S-module spectra, homogeneous classes in a commutative coefficient algebra, and the specified cell structured algebra presentations. They do not establish the general presentable tensor-invertible-coordinate theorem or the graded Ore computation for an arbitrary E1 ring spectrum. Those extensions need their own settled sources and hypotheses; neither a commutative E-infinity specialization nor an ordinary graded-ring Ore theorem supplies the general E1 spectral statement.

## References

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, [DOI:10.1090/surv/047](https://doi.org/10.1090/surv/047). V §1, Definition 1.12, Lemmas 1.13 and 1.15 and equation (1.14), pp. 94–95; VII Definition 4.2 and Corollaries 4.8 and 4.10, pp. 141–142; VIII §2 and Theorems 2.1–2.2, pp. 159–162; VIII Proposition 3.2, Theorems 3.3–3.4 and Corollary 3.5, pp. 163–165; VIII Proposition 4.1 and Theorem 4.2, p. 166.
- C. Braun, J. Chuang and A. Lazarev, [*Derived localisation of algebras and modules*](https://openaccess.city.ac.uk/id/eprint/19012/1/localisation.pdf), Advances in Mathematics 328 (2018), 555–622, [DOI:10.1016/j.aim.2018.02.004](https://doi.org/10.1016/j.aim.2018.02.004), §3.2, Proposition 3.17 and Theorem 3.18; §4.2, Theorem 4.26; §5.2, Definition 5.12, Proposition 5.14 and Remark 5.17. This is the dg-algebra comparison, including full mapping spaces and graded Ore localization, and is listed with that scope rather than as a general ring-spectrum theorem.
