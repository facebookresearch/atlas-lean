# Rightward horizontal moment of honeycomb strip arches

For every nonnegative integer $N$, define the first rightward displacement
moment of the critical arch kernel $K_N$ by

$$
M_N=\sum_{k=1}^{\infty} k K_N(k).
$$

The bottom vertices $U_{k,0}$ have horizontal coordinate $k$, relative to
$U_{0,0}$. The multiplier is the endpoint displacement, not the number of
vertices or edges of a walk. The real sum is zero if it is not summable;
there is no normalization by the total arch mass.

## Depends on

- [Strip arch kernel](arch-kernel.md)
- [Horizontal coordinate](../horizontal.md)

## Sources

- [Definition of the moment, indexed by positive displacement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/Basic.lean#L48-L52)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
