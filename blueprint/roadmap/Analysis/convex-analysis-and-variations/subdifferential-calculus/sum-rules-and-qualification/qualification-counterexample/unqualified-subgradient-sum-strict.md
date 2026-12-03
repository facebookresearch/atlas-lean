# The subgradient sum inclusion can be strict without qualification

Under the coordinate-dual identification (p,q)(a,b)=pa+qb on R², for the tangent disk C and lower half-plane D above, f=I_C,g=I_D satisfy ∂(f+g)(0)=R² while $∂f(0)+∂g(0)=\{0\}×R$, so the unconditional inclusion is strict.

## Proof sketch

$C∩D=\{0\}$, hence f+g is the indicator of{0}, whose every dual functional is normal. The two computed normal cones sum to the vertical axis. The indicator-subdifferential comparison proves both equalities.

## Depends on

- [The extended-real indicator of a set](../convex-functions-and-normal-cones/convex-set-indicator-function.md)

## Proof depends on

- [The indicator subdifferential equals the normal cone](../convex-functions-and-normal-cones/indicator-subdifferential-normal-cone.md)
- [The normal cone at the bottom of a tangent disk](tangent-disk-normal-cone.md)
- [The normal cone of the lower half-plane at its boundary](halfplane-normal-cone.md)

## Sources

- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
- E. K. Ryu and S. Boyd, A Primer on Monotone Operator Methods, Applied and Computational Mathematics 15(1) (2016), 3–43 — [source edition](https://web.stanford.edu/~boyd/papers/pdf/monotone_primer.pdf), §2, subdifferential and proper/closed definitions, printed pp.4–5; normal-cone operator and indicator comparison, printed p.12.
