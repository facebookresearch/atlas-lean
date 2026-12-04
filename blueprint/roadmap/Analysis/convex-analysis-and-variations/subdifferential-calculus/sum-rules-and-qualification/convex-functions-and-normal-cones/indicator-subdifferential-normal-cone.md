# The indicator subdifferential equals the normal cone

For every convex C in real normed X, ∂I_C(x)=N_C(x) for all x.

## Proof sketch

If x∈C, the subgradient inequality on y∈C becomes ⟨p,y-x⟩≤0; on y outside C it is automatic. If x∉C, the finite-value guard makes the subdifferential empty, as is the normal cone.

## Depends on

- [The extended-real indicator of a set](convex-set-indicator-function.md)
- [The dual normal cone of a convex set](dual-normal-cone.md)
- [Subdifferential of a convex function](../../convex-subdifferential.md)

## Proof depends on

- [The subdifferential vanishes outside the finite domain](../subdifferential-empty-outside-domain.md)

## Sources

- Atlas-Lean, public revision a4027e7c17e55751cd10e36adfbe23c97a773398, existing convex-subdifferential implementation — [source edition](https://github.com/facebookresearch/atlas-lean/blob/a4027e7c17e55751cd10e36adfbe23c97a773398/MathlibExt/Analysis/Convex/Subdifferential.lean), MetaMathlibExt.convexSubdifferential and mem_convexSubdifferential_iff, complete definitions; finite-value guards are explicit.
- E. K. Ryu and S. Boyd, A Primer on Monotone Operator Methods, Applied and Computational Mathematics 15(1) (2016), 3–43 — [source edition](https://web.stanford.edu/~boyd/papers/pdf/monotone_primer.pdf), §2, subdifferential and proper/closed definitions, printed pp.4–5; normal-cone operator and indicator comparison, printed p.12.
