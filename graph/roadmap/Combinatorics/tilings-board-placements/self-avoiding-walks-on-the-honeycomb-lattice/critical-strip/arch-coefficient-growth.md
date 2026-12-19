# Three-quarter power bounds for the monic arch coefficient expression

Set $C=\cos(\pi/8)$ and $\eta=2\cos(\pi/4)-1$. There exist real constants
$a,b>0$ such that for every integer $N\ge1$ and every real polynomial $g$
satisfying the homogeneous monic arch-polynomial condition at degree $N$,

$$
aN^{3/4}\le NC-\eta [X^{N-1}]g\le bN^{3/4},
$$

where $[X^{N-1}]g$ is the coefficient of $X^{N-1}$ in $g$.

## Depends on

- [Monic arch-polynomial condition](monic-arch-problem.md)

## Sources

- [Integral representation and uniform coefficient estimate](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/ReflectionIntegrals.lean#L437-L473)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
