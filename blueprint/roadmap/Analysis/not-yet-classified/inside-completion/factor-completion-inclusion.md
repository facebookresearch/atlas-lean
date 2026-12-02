# Canonical isometric inclusion into a factor completion

Let E be an inner product space over an RCLike field 𝕜, and write Ê for its uniform completion.
The canonical map ι_E:E→ₗᵢ[𝕜]Ê sends x to its completion class and preserves its norm
and inner product.

## Implementation

This is the inner-product-space specialization of
[UniformSpace.Completion.toComplₗᵢ](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Completion.lean#L49).
The general construction uses a semiring 𝕜, a seminormed additive commutative group E,
a 𝕜-module structure and uniformly continuous multiplication by each fixed scalar.
It is the canonical completion map bundled as a linear isometry; the inner-product case
above requires no completeness assumption on E.
