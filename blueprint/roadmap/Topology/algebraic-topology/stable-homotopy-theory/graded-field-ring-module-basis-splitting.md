# Modules over a graded-field ring spectrum split by a homogeneous basis

Let K be an actual unital E1 ring spectrum whose nonzero homogeneous coefficient elements are invertible, so pi_*K is a graded division ring. Every RIGHT K-module M has a homogeneous pi_*K-basis B and a K-module equivalence wedge_(b∈B) Sigma^(d_b)K→M lifting that chosen basis, where d_b∈Z. The basis set is unrestricted; no boundedness or pi_0-only hypothesis is imposed. If M is compact in Mod_K, B is finite. The suspension-degree list refers to the chosen homogeneous basis and can change after multiplication by graded periodic units.

## Proof sketch

Choose a homogeneous basis of the graded right module pi_*M over the graded division ring. The actual derived right-free adjunction lifts each element b to a right K-linear map Sigma^(d_b)K→M. Assemble them using the module coproduct into a map from the indicated free right K-module. The actual free-sphere coefficient theorem computes its homotopy as the direct sum of the shifted pi_*K modules, and the map sends its generators to B. It is therefore an isomorphism on all homotopy groups and an equivalence detected in the structured module category. If M is compact, apply compactness to its inverse map into the filtered system of finite subwedges. It factors through a finite one, making pi_*M a retract of a finite free graded module; a graded division ring then gives a finite homogeneous basis. This uses the actual E1 structure as an input and never constructs it from coefficient-field data.

## Depends on

- [module spectra](stable-structure/stable-limits-and-exactness/module-spectra.md)
- [graded right module over associative algebra](../../../Algebra/modules/graded-module-constructions/graded-right-module-over-associative-algebra.md)

## Proof depends on

- [derived right free module adjunction](module-basis-models/derived-right-free-module-adjunction.md)

## Expansion

Actual right-free module mapping/basis model and generic graded right-module coefficient datum. This is a newly authored actual supplier, not previously published/admitted. Keep its genuine model prerequisites until Root binds the right/Kop transport and current parent/source paths. No new native credit assigned.

## Sources

- M.Hovey and N.P.Strickland, Morava K-theories and localisation, MemoirsAMS139, no.666(1999). — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Proposition3.2 FINAL paragraph, printedp19, homogeneous graded-field basis and module-map wedge proof. The proof is stated for K but uses only the indicated graded field/module assumptions; no action on a generic noncommutative function spectrum is imported.
- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), III Definition1.2/Proposition1.3 p.52, Theorem1.4/Corollary1.5 p.53; use the actual source free module on the opposite S-algebra and transport to right modules. III§3 pp.58–61 supplies the derived right/left module convention.
