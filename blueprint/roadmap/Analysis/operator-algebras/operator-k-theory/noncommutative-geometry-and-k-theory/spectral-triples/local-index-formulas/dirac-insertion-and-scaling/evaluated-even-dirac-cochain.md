# The evaluated even Dirac cochain

For even residue data and an even natural number $n\ge2$ with $n>d$, define the scalar multilinear functional

$$C_n(a_0,\ldots,a_n)=\frac12
\langle\langle [D,a_0],\ldots,[D,a_n]\rangle\rangle_{-n/2}.$$

The value is that of the holomorphic continuation at $z=-n/2$, including cancellation of any separate Euler-gamma pole. Its algebraic scalar cochain interpretation uses $N_{\mathbb C}=\operatorname{Hom}_{\mathbb C}(A,\mathbb C)$ with the dual actions $(a\cdot f\cdot b)(x)=f(bxa)$.

## Construction

Each commutator has order zero and a double-bracket term inserts one order-one Dirac operator into $n+1$ factors. The existing trace half-plane contains $-n/2$ because $n>d$, so the bracket is holomorphic there. The formula is multilinear. Tensor currying gives the specified scalar coefficient interpretation.

## Depends on

- [The graded Dirac-insertion double bracket](dirac-insertion-double-bracket.md)
- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)

## Expansion

- Construct the scalar dual bimodule $N_{\mathbb C}=\operatorname{Hom}_{\mathbb C}(A,\mathbb C)$ with $(a\cdot f\cdot b)(x)=f(bxa)$ and its tensor-currying comparison; no augmentation action on scalars is assumed.
- Compare the holomorphic continuation value with scalar cochain evaluation in the chosen normalized model.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem 7.1 and the removable-gamma explanation in Remark 7.2, pp.109–110.
