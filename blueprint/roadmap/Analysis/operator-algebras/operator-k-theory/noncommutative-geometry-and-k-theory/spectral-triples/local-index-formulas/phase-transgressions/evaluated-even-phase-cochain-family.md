# The evaluated even cochain along the phase path

Assume even residue data with separable H and choose even n≥2 with n>d+1. Put d_ta=[D_t,a]. Define

$$C_n^t(a_0,\ldots,a_n)=\frac12\sum_{j=0}^n(-1)^{j+1}\mathscr B_t^{z_n}(d_ta_0,\ldots,d_ta_j,D_t,d_ta_{j+1},\ldots,d_ta_n).$$

These are algebraic scalar cochains in the specified dual coefficient model. Each uses the local phase bracket, rather than assuming D_t belongs to the original selected meromorphic calculus. At t=0 it is the existing evaluated cochain C_n(D).

## Construction

Each commutator is odd and the insertion prefix has degree j+1. Uniform trace regularity supplies the value and C1 parameter dependence; multilinearity and [D_t,I]=0 give normalization. At t=0 the integral agrees on a common trace half-plane with the original bracket and hence with its continuation value.

## Depends on

- [The locally evaluated phase resolvent bracket](local-phase-resolvent-bracket.md)
- [The spectral phase operator family](../phase-calculus/phase-dirac-operator-family.md)
- [The evaluated even Dirac cochain](../dirac-insertion-and-scaling/evaluated-even-dirac-cochain.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Holomorphy and parameter regularity of phase trace brackets](phase-bracket-holomorphy-and-parameter-regularity.md)
- [The phase commutator has order minus t](../phase-calculus/phase-dirac-commutator-order.md)

## Expansion

- Construct the scalar dual coefficient model $N_{\mathbb C}=\operatorname{Hom}_{\mathbb C}(A,\mathbb C)$ with $(a\cdot f\cdot b)(x)=f(bxa)$ and its multilinear/tensor currying.
- Compare the local holomorphic continuation and parameter trace values with the normalized b,B cochain model, retaining the held generic Hochschild construction.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem7.1 cyclic cochain and the phase family in section7.2, pp.109–115.
