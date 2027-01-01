# Reindexing the derivative series for terminal heat flow

**Lemma (Kinnunen, §5.5, Example 5.19, pp. 161–162).** For $t<0$, set $f(t)=\exp(-1/t^2)$ and write $f^{(j)}$ for its $j$th ordinary derivative, with $f^{(0)}=f$. For $x\in\mathbb R$, differentiating each summand of $\sum_{j=0}^{\infty} x^{2j} f^{(j)}(t)/(2j)!$ once in $t$ or twice in $x$ produces the same series after reindexing. This identifies the terms; it does not assert that the sum can be differentiated term by term.

## Proof

Differentiating each summand once in $t$ gives

$$
\sum_{j=0}^{\infty}\frac{x^{2j}}{(2j)!}f^{(j+1)}(t).
$$

For the second spatial derivative, the $j=0$ summand is constant in $x$ and contributes zero. For $j\ge 1$, the factor $(2j)(2j-1)$ from differentiating $x^{2j}$ twice cancels the corresponding factors of $(2j)!$, giving

$$
\sum_{j=1}^{\infty}\frac{x^{2j-2}}{(2j-2)!}f^{(j)}(t).
$$

Replacing the index $j$ in this last sum by $k+1$ gives exactly the time derivative series, in the same order.

## Depends on

- [Classical time derivative](../../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [Partial derivative along a coordinate axis](../../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§5.5, Example 5.19, p. 161](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=164) (the two differentiated series and their reindexing); [continuation on p. 162](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=165) (the same defining series at negative times).
