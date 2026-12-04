# Quantitative characterization by almost bounded bases

For a separable real or complex Banach space $E$ and $\lambda\ge1$, $\lambda$-BAP is equivalent to this property: for every $\epsilon>0$, there are a Banach space $F$ over the same field with a normalized Schauder basis and bounded linear maps $i:E\to F$, $p:F\to E$ with $\|i(x)\|=\|x\|$, $pi=I_E$ and $\|p\|\le1$, whose basis constant is at most $\lambda+\epsilon$ and asymptotic basis constant is at most $\lambda$.

## Proof sketch

Use the sharp theorem in the forward direction. Conversely the ambient basis projections are finite rank, bounded by $\lambda+\epsilon$, and converge pointwise to identity. Compact-uniform convergence therefore gives $(\lambda+\epsilon)$-BAP without changing that bound. Contractive complementation transfers it to $E$, and closure of the constant from above gives $\lambda$-BAP.

## Depends on

- [The lambda-bounded approximation property](../../lambda-bounded-approximation-property.md)
- [The continuous-coordinate Schauder model](../../../schauder-bases/schauder-coordinate-model.md)
- [Asymptotic basis constant](../basis-constants/asymptotic-basis-constant.md)

## Proof depends on

- [Sharp quantitative basis complementation](sharp-bap-basis-complementation.md)
- [BAP passes to bounded isometric complements](bap-bounded-complement-permanence.md)
- [The approximation constant is closed from above](closed-approximation-constant.md)
- [A Schauder basis gives BAP](../../schauder-basis-implies-bap.md)
- [Bounded pointwise convergence is uniform on compact sets](../../bounded-pointwise-compact-uniform-convergence.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Theorem 1.2 and explicit converse from the definition.
