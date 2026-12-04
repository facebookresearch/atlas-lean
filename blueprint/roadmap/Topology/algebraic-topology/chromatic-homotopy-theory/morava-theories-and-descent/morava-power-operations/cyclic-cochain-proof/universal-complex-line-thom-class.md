# The universal complex-line Thom class

Let lambda be the dual tautological line over CP^infinity, chosen so that its ordinary first Chern class evaluates to +1 on CP^1. For a normalized complex-oriented theory E, its Thom space is homotopy equivalent to based CP^infinity and has a fiber-normalized degree-two Thom class; pullback along a line classifier gives the corresponding fiber-normalized class. The chosen equivalence and class must use this same lambda convention. Adams's MU(1) universal-bundle model alone does not identify its coordinate with the projective tautological rather than dual tautological coordinate.

## Proof sketch

Use the source-defined dual line. Atiyah's finite projective homeomorphism is explicitly [v,phi(v)], complex-linear on each fiber. The stage-colimit theorem gives the infinite based projective model with the added last coordinate. After relabeling that coordinate as the base coordinate, the selected fiber is t→[t:1] with positive complex orientation. The literal zero section is the unbased projective shift; its cohomology map has domain CP^infinity_+. Adding that disjoint point makes the shift homotopy based for the Euler-coordinate comparison. The explicit unitary correction gives [Us] as a based representative at the projective base line, without identifying it with the literal zero section. Pulling back the chosen orientation class therefore gives the normalized universal Thom class with the same Euler coordinate. Pullbacks along a specified metric line classifier preserve the normalized fiber class. No anti-linear identification is used.

## Depends on

- [complex orientation](../../../../complex-oriented-cohomology/complex-orientation.md)
- [thom space](../../../../complex-oriented-cohomology/thom-space.md)
- [orientation formal group law](../../../../complex-oriented-cohomology/orientation-formal-group-law.md)

## Proof depends on

- [finite dual line thom projective homeomorphism](../../../../complex-oriented-cohomology/projective-line-thom-models/finite-dual-line-thom-projective-homeomorphism.md)
- [line power thom stage colimit](../../../../complex-oriented-cohomology/projective-line-thom-models/line-power-thom-stage-colimit.md)
- [dual thom fiber and zero section coordinate](../../../../complex-oriented-cohomology/projective-line-thom-models/dual-thom-fiber-and-zero-section-coordinate.md)

## Sources

- J.F.Adams, Stable Homotopy and Generalised Homology, UniversityofChicagoPress1974, originalauthorbookscan. — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-ocr.pdf), PartIIExample2.4,p38, the actual MU(1)/disc-circle collapse model; orientation normalization(2.1),pp37–38.
- M.F.Atiyah, Thom complexes, Proceedings of the London Mathematical Society(3)11(1961)291–310. — [checked edition](https://doi.org/10.1112/plms/s3-11.1.291), §4 pp.303–304, Proposition4.3; §2 pp.296–297, actual finite Thom disk/sphere model.
- Allen Hatcher, Algebraic Topology, Cambridge University Press2002; checked author book edition. — [checked edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Example0.6 pp.6–7; Examples1B.3–4 p.88; Example2.43 p.146; homotopy-extension criterion p.14 and Proposition0.17 pp.15–16.
