# The derived free right module and its mapping adjunction

For an actual unital E1 ring spectrum K, the free right K-module on a spectrum X is F_K^right(X)=X smash K, with action id_X smash mu_K. For a right K-module M there is a natural equivalence of mapping spectra F_K(F_K^right(X),M)≃F_Sp(X,U M). On homotopy, maps Sigma^d K→M classify pi_dM. For an arbitrary set I and integers d_i, the free right module on the wedge of S^(d_i) has graded homotopy direct_sum_(i∈I) Sigma^(d_i)pi_*K as a RIGHT pi_*K-module.

## Proof sketch

Use the actual right-module free/forgetful derived adjunction, or construct it from the published source left-free module on K^op. Transport left K^op modules to right K modules through the symmetric spectrum-level opposite algebra and braiding; the transported free object is X smash K with its displayed right action. This transport is on structured module spectra, not a signless ordinary opposite of a graded coefficient ring. In the EKMM point-set model the source free functor is adjoint to F_L(S,-), and its derived comparison gives the internal smash. Apply that comparison to the arbitrary wedge of homogeneous spheres. Smash distributes over the wedge, and compact stable spheres identify its homotopy as the direct sum of the shifted right coefficient modules. The canonical free-generator maps represent every homotopy element through the derived adjunction.

## Depends on

- [module spectra](../stable-structure/stable-limits-and-exactness/module-spectra.md)
- [free r module on spectrum](../ekmm-topological-module-model/carrier-foundations/unital-modules-and-cell-constructors/free-r-module-on-spectrum.md)

## Proof depends on

- [derived free module smash comparison](../ekmm-topological-module-model/carrier-foundations/unital-modules-and-cell-constructors/derived-free-module-smash-comparison.md)
- [free suspension module homotopy basis](../ekmm-topological-module-model/carrier-foundations/unital-modules-and-cell-constructors/free-suspension-module-homotopy-basis.md)

## Expansion

Actual right/Kop structured-module transport and the derived E1-ring/EKMM module comparison. The complete right-handed statement and source construction are supplied. The current source free helper is left-handed; its use on K^op and the braiding transport must be admitted explicitly, not treated as an already-published right-handed helper.

## Sources

- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), III Definition1.2/Proposition1.3 p.52, Theorem1.4/Corollary1.5 p.53; use the actual source free module on the opposite S-algebra and transport to right modules. III§3 pp.58–61 supplies the derived right/left module convention.
