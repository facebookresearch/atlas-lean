# Matched residue and Morava homology have the same relative acyclic class

Suppose E is a nonzero commutative p-local K(n)-local ring with n>0, K an actual E1 finite-E-cell graded-field residue algebra, and an actual finite type-n F satisfies E smash F in thick_E(K), as in the matched Moore theorem. Then for every E-module M, K tensor_E M=0 if and only if K(n) smash M=0. Therefore the relative residue localization is the module localization for the free E-module on K(n); the underlying spectrum comparison uses the actual free-module localization theorem.

## Proof sketch

The residue has ordinary spectral class K(n) by the finite-local-field theorem. If K(n) smash M=0, then the absolute smash K smash M is zero, and the absolute-to-relative implication gives K tensor_E M=0. Conversely, if K tensor_E M=0, tensoring the finite constructions from K kills (E smash F) tensor_E M, which is F smash M by the actual free-module comparison. Since F has nonzero K(n) homology, the Morava-field Kunneth formula forces K(n)_*M=0. Equality of relative acyclic classes identifies their localization reflections; the free-module-to-spectrum theorem then gives ordinary K(n) localization. This route uses the actual finite witness/category membership and avoids the invalid assertion that every E-module is already K(n)-local.

## Depends on

- [matched moore module is residue torsion](matched-moore-module-is-residue-torsion.md)
- [finite local morava residue underlying class](../residue-module-locality/finite-local-morava-residue-underlying-class.md)

## Proof depends on

- [absolute smash zero relative tensor](absolute-smash-zero-relative-tensor.md)
- [free module localization underlying spectrum](free-module-localization-underlying-spectrum.md)

## Expansion

Matched finite-type witness/field normalization and actual module-to-spectrum localization models. The implication proof is conditional on the concrete sources above; no same-class conclusion is inferred from coefficient equality alone.

## Sources

- M.J.Hopkins and J.H.Smith, Nilpotence and stable homotopy theoryII, Ann.Math.148(1998)1–49. — [checked source](https://doi.org/10.2307/120991), Propositions1.4–1.5 pp.12–13, actual Morava-field wedge/Kunneth formula; field argument in Proposition1.9 p.13.
- A.D.Elmendorf, I.Kriz, M.A.Mandell and J.P.May, Rings, Modules, and Algebras in Stable Homotopy Theory, AMS Surveys47(1997). — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), PropositionVIII1.7 p.157 and actual free-module/tensor comparison III1.4/III3.9 pp.53,60–61.
