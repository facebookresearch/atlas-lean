# The even phase insertion cochain

For the same n and z_n, define Phi_n^t(a0,...,an) by inserting D_t in the tuple (a0 dotD_t,d_ta1,...,d_tan), using the graded prefix signs and the local bracket at z_n. Explicitly its sum has sign $(-1)^{j+1}$ after the j-th factor, since the first factor a0 dotD_t and all subsequent commutators are odd. The cochain is normalized in noninitial slots and is trace-continuous in t. Its coefficient model is the same algebraic scalar dual model.

## Construction

The dot-Dirac word profile is controlled uniformly by the trace estimate. The tuple has n+1 odd factors, so the insertion signs are the displayed ones. The scalar local continuation and parameter regularity make its pointwise cochain values continuous, and a noninitial unit kills its commutator.

## Depends on

- [The locally evaluated phase resolvent bracket](local-phase-resolvent-bracket.md)
- [The evaluated even cochain along the phase path](evaluated-even-phase-cochain-family.md)
- [Differentiation of the phase family on fixed spectral levels](../phase-calculus/phase-family-parameter-derivative.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Holomorphy and parameter regularity of phase trace brackets](phase-bracket-holomorphy-and-parameter-regularity.md)

## Expansion

- Construct the scalar dual coefficient model $N_{\mathbb C}=\operatorname{Hom}_{\mathbb C}(A,\mathbb C)$ with $(a\cdot f\cdot b)(x)=f(bxa)$ and its multilinear/tensor currying.
- Compare the local holomorphic continuation and parameter trace values with the normalized b,B cochain model, retaining the held generic Hochschild construction.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition of Phi_n^t in Lemma7.10 and Remark7.11, p.114.
