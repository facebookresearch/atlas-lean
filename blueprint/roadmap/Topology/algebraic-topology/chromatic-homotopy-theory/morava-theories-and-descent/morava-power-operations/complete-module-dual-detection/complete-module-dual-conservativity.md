# The R-dual detects equivalences between residue-local modules

With the residue-local datum, the internal R-function dual functor D_R=F_R(-,R) is conservative on K-local R-modules. In particular a K-local X with D_RX=0 is zero. The locality hypothesis on X is essential.

## Proof sketch

Because K is built from R by finitely many cofibers and retracts, D_RX=0 implies Map_R(X,K)=0. The actual extension/restriction adjunction gives Map_K(X tensor_R K,K)=0. A module over the graded-field ring spectrum K splits by a homogeneous basis. If X tensor_R K were nonzero, projection onto one basis summand would give a nonzero map into a shift of K, contradicting the vanishing of the full mapping spectrum. Hence X is K-acyclic as well as local and therefore zero. Apply this argument to the cofiber of a map between local modules to obtain conservativity.

## Depends on

- [residue local module datum](residue-local-module-datum.md)

## Proof depends on

- [residue extension restriction mapping](residue-extension-restriction-mapping.md)
- [graded field ring module basis splitting](../../../../stable-homotopy-theory/graded-field-ring-module-basis-splitting.md)

## Sources

- M.Hovey and N.P.Strickland, Morava K-theories and localisation, MemoirsAMS139, no.666(1999). — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/kn-private.pdf), Proposition3.2 final homogeneous-basis argument, pp.18–19; use only its actual ring-module splitting, not an unqualified function-spectrum action.
- C.Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition3.5 p.335, finiteness/dual application in the localized §3.5 context.
