# Block maxima or threshold excesses?

Let $X$ have real CDF $F$. At any threshold $u$ with $F(u)<1$, the **excess** is $X-u$ conditional on $X>u$. Its CDF is zero for $y<0$ and, for $y\ge0$, is exactly

$$
F_u(y)=\Pr(X-u\le y\mid X>u)=\frac{F(u+y)-F(u)}{1-F(u)}.
$$

## Expansion

Statement prerequisites:

- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13 (the exact excess law)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24)
- [QRM Tutorial, *Extreme value theory*, Theorem 5.15 (the high-threshold approximation)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=26)
- [QRM Tutorial, *Extreme value theory*, §5.1.4 (return levels)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=18)
- [QRM Tutorial, *Extreme value theory*, §5.2.1, Example 5.14, parts 1–2: exact exponential and GPD excess laws](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=25)
- [QRM Tutorial, *Extreme value theory*, §5.1.4, Remark 5.10: the block-size trade-off](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=17)
