# Besley-Coate political economy of centralization

When a central legislature can set different spending in each district, it internalizes spillovers that decentralized districts ignore, but cost sharing gives voters a motive to elect delegates who want more spending than they do.

**Setting.** Two districts $i=1,2$ of mass one each. A resident of district $i$ with taste $\lambda>0$ has utility

$$
x+\lambda\big[(1-\kappa)\ln g_i+\kappa\ln g_{-i}\big],\qquad \kappa\in[0,\tfrac12],
$$

where $g_i>0$ is public spending in $i$ at unit cost and $\kappa$ measures spillovers; the median taste in $i$ is $\lambda_i>0$. Under decentralization each district finances its own spending and its median sets $g_i^D=(1-\kappa)\lambda_i$. Under centralization costs are shared equally and a cooperative legislature of delegates with tastes $\hat\lambda_1,\hat\lambda_2$ maximizes the sum of delegate surpluses, giving $g_i^C=(1-\kappa)\hat\lambda_i+\kappa\hat\lambda_{-i}$. Aggregate surplus at median tastes is

$$
W(g)=\sum_{i=1}^2\lambda_i\big[(1-\kappa)\ln g_i+\kappa\ln g_{-i}\big]-g_1-g_2 .
$$

**Theorem (Besley and Coate 2003).**

1. With sincere delegates, $\hat\lambda_i=\lambda_i$, centralization yields the unique maximizer of $W$, so $W(g^C)\ge W(g^D)$, with equality if and only if $\kappa=0$.
2. If $\lambda_1=\lambda_2=\lambda$ and $\kappa<\tfrac12$, then at the sincere profile the derivative of the utility of the median of district $i$ with respect to its delegate taste $\hat\lambda_i$ equals $2(\kappa-\tfrac12)^2>0$; so, if delegates with slightly higher tastes are available, sincere delegation is not an equilibrium of the delegation stage, and each district prefers a delegate with a stronger taste for spending than its median.

## Expansion

- Item 1: $W$ is strictly concave; its first-order conditions give $g_i=(1-\kappa)\lambda_i+\kappa\lambda_{-i}$, which equals $g^D$ iff $\kappa=0$.
- Item 2: differentiate the median utility under centralization, with the cost share $(g_1+g_2)/2$, through $g^C(\hat\lambda)$ and evaluate at $\hat\lambda_1=\hat\lambda_2=\lambda$.
- Relate both items to the decentralization theorem as the case $\kappa=0$.

## Depends on

- [Oates decentralization theorem](oates-decentralization-theorem.md)

## Proof depends on

- [Oates decentralization theorem](oates-decentralization-theorem.md)

## Sources

- Besley and Coate (2003), Centralized versus decentralized provision of local public goods: a political economy approach, Journal of Public Economics: [doi:10.1016/s0047-2727(02)00141-x](https://doi.org/10.1016/s0047-2727(02)00141-x)
