# Signed boundary flux in a critical stepped honeycomb strip

Let $N\ge1$ be an integer, fix the step at column zero, and let
$i\in\mathbb Z$ be any bottom start column. Write $H_N(i,j)$ for the
bottom-to-bottom arch kernel, $S_N(i)$ for the kernel to the exposed side
port, and $\lambda=\pi/8$. The signed boundary flux identity is

$$
\sin(3\lambda)\left(\sum_{j<i}H_N(i,j)-\sum_{j>i}H_N(i,j)\right)
  +\sin(\lambda)S_N(i)=0.
$$

The sums run over integer bottom endpoints in the stepped domain. The top
boundary does not contribute to this imaginary-part identity.

## Depends on

- [Stepped-strip arch kernel](stepped-arch-kernel.md)
- [Stepped-strip side kernel](stepped-side-kernel.md)

## Proof depends on

- [Critical strip summability](strip-sums-finite.md)

## Sources

- [Left and right sums and signed flux](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/SidePaths.lean#L300-L329)
- [Turning signs and physical stepped flux](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Combinatorics/StripMass/PhysicalPorts.lean#L449-L539)
- [Verification of the named Lean solution](../../../../../sources/critical-honeycomb-strip-evidence.md)
