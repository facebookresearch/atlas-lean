# Continuous maps act on path components

A continuous map $f:X\to Y$ induces the function $\pi_0^{\mathrm{path}}f:\pi_0^{\mathrm{path}}X\to\pi_0^{\mathrm{path}}Y$, given by $[x]\mapsto[f(x)]$. These maps preserve identity functions and composition, defining a functor from topological spaces to sets. Restriction gives a functor $\pi_0:\mathsf{CG}_u\to\mathrm{Set}_u$.

## Proof sketch

A path from $x$ to $x'$ composes with $f$ to give a path from $f(x)$ to $f(x')$; native Joined.map supplies exactly this compatibility. Quotient descent therefore defines the displayed map. Quotient induction verifies identity and composition on representatives.

## Depends on

- [Path component quotient](path-component-quotient.md)
- [Compactly generated category](compactly-generated-category.md)
- [Path component](../../general-topology/path-component.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Connected/PathConnected.lean), Joined.map; lines 86–88; quotient descent ZerothHomotopy.lift lines 153–162.
