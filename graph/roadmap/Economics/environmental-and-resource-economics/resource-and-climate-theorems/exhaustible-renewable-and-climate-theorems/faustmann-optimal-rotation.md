# Faustmann optimal forest rotation

For an infinite sequence of identical forest rotations, the rotation maximizing bare land value equates the marginal growth of timber value to interest on both the standing timber and the land, and is shorter than the single-rotation rotation.

**Setting.** Timber value at stand age $T$ is $V(T)$, with $V\in C^{1}$ and $V(T)>0$ for $T>0$; each rotation begins with a planting cost $k\ge0$, and the discount rate is $r>0$. Bare land value for rotation length $T>0$ is

$$
L(T)=\frac{V(T)e^{-rT}-k}{1-e^{-rT}}.
$$

**Theorem (Faustmann 1849; Samuelson 1976).** If $T^*>0$ is an interior maximizer of $L$ with $L(T^*)>0$, then $V(T^*)>k$ and

$$
\frac{V'(T^*)}{V(T^*)-k}=\frac{r}{1-e^{-rT^*}},\qquad\text{equivalently}\qquad V'(T^*)=rV(T^*)+rL(T^*).
$$

If in addition $V'/V$ is strictly decreasing and $T_F$ satisfies $V'(T_F)/V(T_F)=r$ (the single-rotation rule), then $T^*<T_F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Faustmann (1849), Calculation of the value which forest land and immature stands possess for forestry, reprinted in Journal of Forest Economics (1995).
- [Samuelson (1976), Economics of Forestry in an Evolving Society, Economic Inquiry 14, 466-492](https://doi.org/10.1111/j.1465-7295.1976.tb00437.x)
