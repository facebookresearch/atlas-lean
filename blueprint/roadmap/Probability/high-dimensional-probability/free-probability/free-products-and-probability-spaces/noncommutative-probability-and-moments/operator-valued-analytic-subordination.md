# Analytic operator-valued subordination

If self-adjoint x and y are free over B, there is a unique pair of analytic maps ω₁,ω₂ :
H⁺(B) → H⁺(B) with Im ω_j(b) ≥ Im b, F_x(ω₁(b))+b = F_y(ω₂(b))+b = ω₁(b)+ω₂(b), and
G_x(ω₁(b)) = G_y(ω₂(b)) = G_{x+y}(b). Here ω₁ is the fixed point of h_y(h_x(·)+b)+b, and
ω₂ uses the reversed order.

## Proof sketch

Near zero, invert the moment-generating map C_x and use addition of the operator-valued
R transform. The carefully controlled change b ↦ b^{−1} identifies this local solution
with the upper-half-plane fixed point. Analytic continuation gives the identities on the
whole half-plane.

## Depends on

- [Freeness with amalgamation](../free-products-and-freeness/amalgamated-free-independence.md)
- [Matricial operator-valued Cauchy transforms](../../free-limits-and-transforms/operator-valued-cauchy-transform.md)

## Proof depends on

- [The subordination fixed-point iteration](operator-valued-subordination-fixed-point.md)
- [Addition of the operator-valued R transform](operator-valued-r-additivity.md)

## Sources

- Serban Belinschi, Tobias Mai and Roland Speicher, Analytic subordination theory of operator-valued free additive convolution and the solution of a general random matrix problem, Journal für die reine und angewandte Mathematik 732 (2017), 21–53, DOI 10.1515/crelle- 2014-0138 — [checked edition](https://arxiv.org/abs/1303.3196), Theorem 2.2 and full proof, pp.7–14.
