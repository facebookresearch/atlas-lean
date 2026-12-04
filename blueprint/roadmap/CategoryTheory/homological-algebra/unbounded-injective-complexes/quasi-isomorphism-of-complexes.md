# Quasi-isomorphisms of homological complexes

Let $C$ be a category with zero morphisms, let $c$ be a complex shape indexed by $I$,
and let $K,L$ be homological complexes of shape $c$ with homology in every degree.
A morphism $f:K\to L$ is a quasi-isomorphism if the induced morphism
$H_i(f):H_i(K)\to H_i(L)$ is an isomorphism for every $i\in I$.

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [QuasiIso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/QuasiIso.lean#L137-L143), with QuasiIsoAt and its homology-map characterization, lines 33–43 and 65–69.
