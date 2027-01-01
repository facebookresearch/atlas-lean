# Stiglitz efficient growth with exhaustible resources

With Cobb-Douglas technology, exogenous technical progress and population growth, smooth interior efficient paths obey the Hotelling-Solow condition, and positive per-capita consumption growth is feasible exactly when technical progress outpaces the resource share times population growth.

**Setting.** Output is $Y=e^{\lambda t}K^{\alpha_1}R^{\alpha_2}L^{\alpha_3}$ with $\alpha_i>0$, $\alpha_1+\alpha_2+\alpha_3=1$, $\lambda>0$, $L_t=L_0e^{nt}$, $n\ge0$, $\dot K=Y-C$, and $\int_0^\infty R_t\,dt\le S_0$ with $S_0>0$.

**Theorem (Stiglitz 1974).** On every time interval on which it is smooth with $K_t,R_t,C_t>0$, an efficient path satisfies

$$
\frac{1}{F_R}\frac{dF_R}{dt}=F_K.
$$

An efficient path can also use up its capital and the whole stock in finite time; the marginal products are not defined after that. If $\lambda>\alpha_2n$, then for every

$$
g<\frac{\lambda-\alpha_2n}{\alpha_2+\alpha_3}
$$

there is a feasible path along which per-capita consumption grows asymptotically at rate $g$. If $\lambda<\alpha_2n$, no feasible path has per-capita consumption growing at a positive asymptotic exponential rate.

## Expansion

- Derive the efficiency condition from intertemporal arbitrage between holding capital and leaving resource in the ground.
- On constant-savings balanced paths with $s<\alpha_1$, combine the efficiency condition with the growth accounting identity to get output growth as a function of $s$.
- Letting $s\uparrow\alpha_1$ drives resource decline to zero and per-capita growth to $(\lambda-\alpha_2n)/(\alpha_2+\alpha_3)$.
- Bound per-capita growth on arbitrary feasible paths by the balanced-path supremum to obtain the converse.

## Depends on

- [Exhaustible resource extraction program](exhaustible-resource-extraction-program.md)

## Proof depends on

- [Solow maximin consumption with exhaustible resources](solow-maximin-exhaustible-resources.md)

## Sources

- [Stiglitz (1974), Growth with Exhaustible Natural Resources: Efficient and Optimal Growth Paths, Review of Economic Studies 41, 123](https://doi.org/10.2307/2296377)
