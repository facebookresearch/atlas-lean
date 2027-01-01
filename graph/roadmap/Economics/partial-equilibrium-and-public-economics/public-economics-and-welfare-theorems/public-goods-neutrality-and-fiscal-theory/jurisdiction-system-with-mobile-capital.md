# System of jurisdictions with mobile capital and local public goods

Jurisdictions with immobile residents tax capital located within their borders to fund local public goods, while a fixed stock of perfectly mobile capital moves until net-of-tax returns are equal everywhere; tax rates are chosen noncooperatively.

**Setting.** There are $N\ge2$ jurisdictions. Jurisdiction $i$ has an immobile resident population of mass one and output $F_i(K_i)$ from the capital $K_i\ge0$ located there, with $F_i$ continuous on $[0,\infty)$ and twice continuously differentiable for $K_i>0$, $F_i'>0$, $F_i''<0$, $F_i'(0^+)=\infty$. The world capital stock $\bar K>0$ is fixed and residents of $i$ own $\bar k_i\ge0$, with $\sum_i\bar k_i=\bar K$. Jurisdiction $i$ levies a per-unit source-based tax $t_i\ge0$ on capital located in $i$ and spends the revenue on a local public good $G_i=t_iK_i$, produced one-for-one from the private good.

**Definition (Capital-market equilibrium and tax game).** Given $t=(t_1,\dots,t_N)$, a capital-market equilibrium is $(K_1,\dots,K_N,r)$ with $r\in\mathbb R$ the common net return and

$$
F_i'(K_i)-t_i=r\quad(i=1,\dots,N),\qquad \sum_{i=1}^NK_i=\bar K.
$$

Residents of $i$ consume $x_i=F_i(K_i)-F_i'(K_i)K_i+r\bar k_i$ and enjoy $U(x_i,G_i)$, with $U$ strictly increasing and quasiconcave. Each government chooses $t_i$ to maximize its residents' utility taking the others' rates as given, anticipating the induced equilibrium; a tax-competition equilibrium is a Nash equilibrium of this game. Jurisdictions are small when each takes $r$ as fixed, so that

$$
\frac{\partial K_i}{\partial t_i}=\frac{1}{F_i''(K_i)}<0.
$$

A small open economy is the case of a single jurisdiction facing a fixed world return $r$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Zodrow and Mieszkowski (1986), Pigou, Tiebout, property taxation, and the underprovision of local public goods, Journal of Urban Economics: [doi:10.1016/0094-1190(86)90048-3](https://doi.org/10.1016/0094-1190(86)90048-3)
