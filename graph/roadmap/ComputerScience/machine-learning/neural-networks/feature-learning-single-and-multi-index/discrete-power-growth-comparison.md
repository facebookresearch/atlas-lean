# Comparison bounds for discrete power growth

Let $k\ge 2$ be an integer, and let $a_0,a_1,b_0,b_1$ be positive reals with $a_0\le b_0$ and $a_1\le b_1$. Suppose a positive real sequence $(u_t)_{t\ge 0}$ satisfies, at every nonnegative integer $t$,

$$
a_0+a_1\sum_{s=0}^{t-1}u_s^{k-1}\le u_t\le b_0+b_1\sum_{s=0}^{t-1}u_s^{k-1},
$$

with an empty sum at $t=0$. If $k=2$, then $a_0(1+a_1)^t\le u_t\le b_0(1+b_1)^t$. If $k>2$, put $p=k-2$. The upper comparison is

$$
u_t^{-p}\ge b_0^{-p}-p b_1t.
$$

For every real threshold $\Delta>0$, the lower comparison, conditional on $u_t<\Delta$, is

$$
u_t^{-p}\le a_0^{-p}-\frac{p a_1t}{(1+a_1\Delta^p)^{p+1}}.
$$

In particular, if the right-hand side of the last inequality is nonpositive, then $u_t\ge\Delta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics, COLT 2023, PMLR 195, published proceedings version, Appendix C.4, Lemma 17 and its proof. https://proceedings.mlr.press/v195/abbe23a/abbe23a.pdf
