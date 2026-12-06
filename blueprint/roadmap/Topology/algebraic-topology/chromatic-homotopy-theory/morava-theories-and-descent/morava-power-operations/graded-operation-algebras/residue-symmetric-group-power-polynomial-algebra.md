# Polynomial residue homology of symmetric-group powers

For $n\ge 1$ and prime $p$, let $K$ be the even-periodic Morava residue theory with $K_*=\mathbb F_{p^n}[u^{\pm1}]$, $|u|=-2$. The weight-graded $K_*$-algebra

$$
\bigoplus_{m\ge 0} K_*((B\Sigma_m)_+),
$$

with product induced by the block inclusions $\Sigma_i\times\Sigma_j\hookrightarrow\Sigma_{i+j}$, is a polynomial algebra on homogeneous generators of positive weight. Each weight is finite free over $K_*$; the weight-zero piece is $K_*$. The subscript $+$ denotes a disjoint basepoint.

## Proof sketch

The stable transfers for the block inclusions give the coproduct. With the block-inclusion product, this yields the connected finite-type weight grading used in Strickland's proof. Kashiwabara's calculation injects this algebra into $K_*\Omega^\infty BP$ with its same product. The target has no nilpotents; the connected commutative Hopf-algebra structure theorem over the perfect residue field therefore leaves only polynomial factors. Strickland works in periodic degree zero over $\mathbb F_{p^n}$; the weights and polynomial generators are unchanged by extending that graded residue field. Polynomiality also descends through a faithfully flat extension of graded fields: lift a homogeneous basis of the indecomposables, then use generation by induction on weight and the fixed-weight dimension comparison over the extension.

## Depends on

- [Morava E-theory](../../../morava-e-theory.md)
- [The finite Morava E residue module](../../morava-theory-constructions/spectral-realizations-and-actions/morava-e-residue-module.md)

## Sources

- N. P. Strickland, *Morava E-theory of symmetric groups*, Topology 37(4) (1998), 757–779. — [journal edition](https://doi.org/10.1016/S0040-9383(97)00054-2); [arXiv v1](https://arxiv.org/abs/math/9801125v1), Proposition 5.1 and proof, printed p. 7, and Theorem 3.2 for the finite-type and parity inputs.
- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [journal edition](https://doi.org/10.4310/HHA.2009.v11.n2.a16), §3.1 for the perfect-field setting and proof of Proposition 7.2 for the polynomial input.
