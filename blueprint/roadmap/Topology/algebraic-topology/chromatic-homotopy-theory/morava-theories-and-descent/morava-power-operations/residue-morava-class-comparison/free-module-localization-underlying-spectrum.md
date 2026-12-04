# Free-spectrum module homology localization has the correct underlying spectrum

Let R be an EKMM S-algebra, T a CW-spectrum, and Q=F_R(T) its actual free LEFT R-module. A module localization M→L_Q^R M is, on underlying spectra, T-localization. For commutative R this agrees with the canonical right-module convention. The localizer and the free/module model, not an unlocalized-module locality assertion, are part of the hypothesis.

## Proof sketch

EKMM identifies Q-homology of an R-module with T-homology of its underlying spectrum. Thus the module localization map is a T-equivalence. If W is a T-acyclic spectrum, its actual free R-module is Q-acyclic; module locality of the target and the derived free/function adjunction make [W,target]=[F_R(W),target]_R=0 in every degree. Hence the target is T-local. This is exactly the source universal-property argument, and it needs the actual free model rather than the naive point-set forgetful adjunction.

## Depends on

- [free r module on spectrum](../../../../stable-homotopy-theory/ekmm-topological-module-model/carrier-foundations/unital-modules-and-cell-constructors/free-r-module-on-spectrum.md)
- [module spectra](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)

## Proof depends on

- [derived free module smash comparison](../../../../stable-homotopy-theory/ekmm-topological-module-model/carrier-foundations/unital-modules-and-cell-constructors/derived-free-module-smash-comparison.md)

## Expansion

Actual CW-spectrum/free-left-module localization model and commutative right-module transport. Source scope is explicit; inherit the real module/CW/derived-free comparison instead of assuming a bare free-spectrum notation is that model.

## Sources

- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), PropositionVIII1.7 and complete proof p.157; TheoremVIII1.6 p.157 localization existence; III1.3 p.52 actual free/function adjunction.
