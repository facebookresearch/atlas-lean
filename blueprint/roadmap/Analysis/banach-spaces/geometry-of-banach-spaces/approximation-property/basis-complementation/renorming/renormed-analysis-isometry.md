# The renormed analysis map is isometric

The map $A:E\to F_W$ satisfies $\rho(Ax)=\|x\|$.

## Proof sketch

For $t>0$, $Ax\in tW$ implies $\|BAx\|\le t$ and hence $\|x\|\le t$. Conversely, if $\|x\|\le t$, synthesis has norm at most $t$ and every prefix has norm at most $tC_k$ by the controlled expansion. Thus $Ax\in tW$. Taking the infimum over $t>0$ proves the isometry.

## Depends on

- [Analysis and synthesis operators](../coefficient-spaces/analysis-synthesis-operators.md)
- [The controlled renorming disk](controlled-renorming-disk.md)
- [The controlled norm is equivalent and complete](controlled-norm-equivalence.md)

## Proof depends on

- [The analysis–synthesis splitting](../coefficient-spaces/analysis-synthesis-splitting.md)
- [A controlled normalized identity expansion](../approximating-operators/controlled-rank-one-identity-expansion.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Isometric analysis embedding, printed p. 6.
