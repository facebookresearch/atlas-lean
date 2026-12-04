# The residue formula with arbitrary finite pole order

For p>0 of the invertible data’s parity, Phi_p is the finite sum over multi-indices k=(k_1,…,k_p) with k_j≥0 and p+|k|≤d of c_(p,k) times Res_(s=0)[GammaEuler(s+p/2+|k|)Tr(eta a_0 nabla^k_1([D,a_1])⋯nabla^k_p([D,a_p])Delta^(−s−p/2−|k|))], where |k|=sum k_j, k!=product k_j!, c_(p,k)=(−1)^|k|/[k! product_(j=1)^p(k_1+⋯+k_j+j)], nabla(X)=[Delta,X], and eta=Gamma in even parity and I in odd parity. Even degree zero retains the separate gamma-at-zero residue.

## Proof sketch

Substitute z=s−p/2 in the verified multiple-zeta expansion. A sufficiently long finite truncation has a remainder holomorphic at zero. The term with index k is holomorphic there if p+|k|>d, so only the displayed finite set remains. For a higher-order zeta pole the Taylor derivatives of the holomorphic gamma factor contribute to its residue; the factor stays inside. This uses Proposition4.14’s actual expansion, while the fixed gamma coefficient displayed in Theorem5.6 is the simple-pole specialization. The cochain realization remains held; no index comparison is claimed.

## Depends on

- [The spectral residue cochain](spectral-residue-cocycle.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)

## Proof depends on

- [Expansion of a multiple zeta bracket](../multiple-zeta-brackets/multiple-zeta-asymptotic-expansion.md)
- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)
- [The residue is additive](../../../../../../complex-analysis/cauchy-theory/residues/residue-add.md)
- [The residue is homogeneous](../../../../../../complex-analysis/cauchy-theory/residues/residue-smul.md)
- [Residue eq zero of eventually differentiable At](../../../../../../complex-analysis/cauchy-theory/residues/residue-eq-zero-of-eventually-differenti.md)

## Expansion

- Use the held coefficient cochain realization when interpreting this scalar multilinear residue formula as Phi_p.
- Implement the finite multi-index truncation and germ/residue linearity with the gamma factor inside; do not replace it by its value for a higher-order pole.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Proposition4.14 expansion, pp.98–99; Theorem5.6 and proof, pp.105–106; gamma dependence retained from the actual expansion.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 Definition5 and the Hochschild coboundary, p.192; coefficient model reused with its existing construction hold.
