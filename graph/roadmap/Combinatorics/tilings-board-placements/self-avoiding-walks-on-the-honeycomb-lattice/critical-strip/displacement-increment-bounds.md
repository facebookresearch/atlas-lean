# Critical honeycomb arch-moment increment is comparable to bridge mass

Let $M_N$ be the straight-strip rightward arch moment and $B_N$ the
straight-strip bridge mass. Put $\lambda=\pi/8$,
$\rho=(2+\sqrt{2})^{-1/2}$ and $r=\sin(\lambda)/\sin(3\lambda)$.
For every integer $N\ge1$,

$$
r\rho B_N\le M_{N+1}-M_N\le (r/\rho)B_N.
$$

The two comparison factors are strictly positive and independent of $N$.

## Depends on

- [Rightward arch-displacement moment](displacement-moment.md)
- [Total strip bridge mass](../strip-mass.md)
- [Critical activity](../critical-activity.md)

## Proof depends on

- [Moment increment as side mass](displacement-moment-increment.md)
- [Side mass bounded by the neighboring strip bridge masses](stepped-side-mass-bounds.md)
- [Monotonicity of strip bridge mass](bridge-mass-monotone.md)

## Sources

- [Successive-width bounds and positive uniform constants](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/SidePaths.lean#L390-L440)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
