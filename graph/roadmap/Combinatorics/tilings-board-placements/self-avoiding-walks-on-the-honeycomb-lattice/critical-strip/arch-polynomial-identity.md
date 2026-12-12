# Arch-polynomial identity for the horizontal displacement moment

For every integer $N\ge1$, there exists a real polynomial $g$ satisfying
the homogeneous monic arch-polynomial condition at degree $N$ such that

$$
M_N = N C - \eta [X^{N-1}]g,
$$

where $M_N$ is the rightward displacement moment in the straight strip,
$C=\cos(\pi/8)$, $\eta=2\cos(\pi/4)-1$, and $[X^{N-1}]g$ is the
coefficient of $X^{N-1}$ in $g$.

## Depends on

- [Rightward arch-displacement moment](displacement-moment.md)
- [Monic arch-polynomial condition](monic-arch-problem.md)

## Proof depends on

- [Summability of the displacement series](strip-sums-finite.md)

## Sources

- [Straight-strip physical arch formula](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/NorthMass.lean#L403-L427)
- [Polynomial evaluation giving the arch coefficient](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/NorthBijection.lean#L505-L520)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
