# Comonotonic sums are convex-order maximal

Among all random vectors with given integrable marginals, the comonotonic one, built from a single uniform variable, makes the sum largest in convex order, so it bounds every stop-loss premium of the sum.

**Setting.** Let $X=(X_1,\dots,X_n)$ be a random vector with integrable marginals $F_1,\dots,F_n$ and $S=X_1+\dots+X_n$. Let $U$ be uniform on $(0,1)$, $F_i^{-1}(p)=\inf\{x:F_i(x)\ge p\}$, and define the comonotonic sum

$$
S^c=\sum_{i=1}^n F_i^{-1}(U).
$$

**Theorem (Meilijson and Nádas 1979; Kaas, Dhaene and Goovaerts 2000).** $S$ is smaller than $S^c$ in convex order: $E[S]=E[S^c]$ and

$$
E\big[(S-d)^+\big]\le E\big[(S^c-d)^+\big]\quad\text{for all }d\in\mathbb{R},
$$

equivalently $E[\varphi(S)]\le E[\varphi(S^c)]$ for every convex $\varphi$ for which both expectations exist.

## Depends on

None.

## Proof depends on

None.

## Sources

- [R. Kaas, J. Dhaene, M. J. Goovaerts, Upper and lower bounds for sums of random variables, Insurance: Mathematics and Economics 27 (2000) 151–168](https://doi.org/10.1016/s0167-6687(00)00060-3)
- [I. Meilijson, A. Nádas, Convex majorization with an application to the length of critical paths, Journal of Applied Probability 16 (1979) 671–677](https://doi.org/10.2307/3213097)
