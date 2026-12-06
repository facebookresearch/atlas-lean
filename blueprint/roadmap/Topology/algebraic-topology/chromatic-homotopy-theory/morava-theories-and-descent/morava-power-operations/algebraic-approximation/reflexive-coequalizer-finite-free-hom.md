# Hom from a finite-free graded module preserves reflexive coequalizers

Let \(F\) be a finite sum of shifts of the free rank-one \(E_*\)-module. The
set-valued functor of degree-preserving maps \(\operatorname{Hom}_{E_*}(F,-)\)
preserves reflexive coequalizers of graded coefficient modules.

## Proof sketch

If \(f,g:A\rightrightarrows B\) have common section \(s\), their coequalizer is
\(B/\operatorname{im}(f-g)\). A map from \(F\) to this quotient lifts by choosing
homogeneous preimages of its basis values. If two maps \(b',b:F\to B\) have the
same image in the quotient, lift their difference to \(a:F\to A\) with
\((f-g)a=b'-b\), again on the homogeneous basis. Then \(c=a+s(b-ga)\) satisfies
\(fc=b'\) and \(gc=b\). Thus the set coequalizer identifies exactly the maps with
the same image in the module coequalizer.

## Depends on

- [Two-periodic homotopy modules of Morava E](../e-modules-and-completion/two-periodic-homotopy-modules.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, proof of Proposition 4.6, pp. 344–345 (arXiv v2 Proposition 4.12).
