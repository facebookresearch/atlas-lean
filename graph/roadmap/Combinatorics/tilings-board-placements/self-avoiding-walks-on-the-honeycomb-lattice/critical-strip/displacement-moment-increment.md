# Arch-displacement moment increment equals a multiple of side mass

For each integer $N\ge1$ let $M_N$ and $M_{N+1}$ be the rightward arch
moments in the two straight strips. Set $\lambda=\pi/8$ and let $S_N(i)$
be the critical side kernel in the stepped strip at column zero. Then

$$
\sin(3\lambda)(M_{N+1}-M_N)=\sin(\lambda)\sum_{i\in\mathbb Z} S_N(i).
$$

## Depends on

- [Rightward arch-displacement moment](displacement-moment.md)
- [Stepped-strip side kernel](stepped-side-kernel.md)

## Proof depends on

- [Critical strip summability](strip-sums-finite.md)
- [Signed flux across the stepped strip](stepped-boundary-flux.md)

## Sources

- [Side-kernel summability and telescoping identity](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/SidePaths.lean#L327-L380)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
