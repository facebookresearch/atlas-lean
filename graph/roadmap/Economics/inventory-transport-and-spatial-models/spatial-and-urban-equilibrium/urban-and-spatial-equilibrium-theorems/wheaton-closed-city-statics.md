# Wheaton closed-city comparative statics

In the closed monocentric city with absentee landlords, a larger population lowers utility, raises land rent at every occupied location and pushes out the urban boundary, while a higher commuting rate lowers utility and pulls the boundary in.

**Setting.** Take the closed-city equilibrium of the monocentric city model with linear commuting cost $T(x)=tx$, $t>0$, income $Y$, agricultural rent $R_A\ge 0$ and population $N>0$, and assume the bid rent is continuously differentiable in $(x,u,N,t)$ and the two equilibrium equations of the Expansion have a nonsingular Jacobian in $(u,x_f)$, so that $u^*$, $x_f$ and, away from the moving boundary, the rent $R$ are differentiable functions of the parameters. Assume land is a normal good in the following strict sense. Let $e(R,u)=\inf_{s>0}\big(Z(s,u)+Rs\big)$ be the expenditure needed for utility $u$ at rent $R$, so that $e(\psi(x,u),u)=Y-tx$. In the range of rents and utilities considered, $e$ is twice continuously differentiable with $e_u>0$, and the compensated lot size $s=e_R>0$ satisfies $s_R\le0$ and $s_u>0$; the population integral may be differentiated under the integral sign.

**Theorem (Wheaton 1974).**

1. Population: $\partial u^*/\partial N<0$, $\partial x_f/\partial N>0$, and $\partial R(x)/\partial N>0$ for every $x\in[0,x_f)$.
2. Commuting cost: $\partial u^*/\partial t<0$ and $\partial x_f/\partial t<0$; there is $\hat x\in(0,x_f)$ such that $\partial R(x)/\partial t>0$ for $x<\hat x$ and $\partial R(x)/\partial t<0$ for $\hat x<x<x_f$: rent rises near the centre and falls near the boundary. This does not say that the rent curve becomes steeper everywhere, and at the moving boundary itself $R=\max\{\psi,R_A\}$ need not be differentiable in the parameters.

## Expansion

- Write the equilibrium as the two equations $\psi(x_f,u^*;t)=R_A$ and $\int_0^{x_f}L(x)/s(x,u^*;t)\,dx=N$ in the unknowns $(u^*,x_f)$.
- For $N$: if $u^*$ did not fall, bid rents would not rise and the city could not house more people, a contradiction; lower $u^*$ raises $\psi$ everywhere and moves the boundary out. Precisely, a higher $u$ lowers $x_f$ and $\psi$ and raises every lot size, so the population housed is strictly decreasing in $u$.
- For $t$: show that $u^*$ falls, so rents near the centre rise, and use the population constraint to show the boundary contracts, which forces rents near the edge to fall. Write $u_t,R_t$ for derivatives in $t$. The equation $e(R,u)+tx=Y$ gives $R_t=(-x-e_uu_t)/s$ inside the city and $t\,\partial x_f/\partial t=-x_f-e_u(R_A,u)\,u_t$ at the boundary.
- If $u_t\ge0$, rents do not rise, lots do not shrink and the boundary moves in; if $u_t\le-x_f/e_u(R_A,u)$, then rents rise because $e_{uR}=s_u>0$, lots shrink and the boundary does not move in. Both contradict the fixed population, so $-x_f/e_u(R_A,u)<u_t<0$ and the boundary moves in. The numerator $-x-e_uu_t$ of $R_t$ then decreases strictly in $x$ from a positive value at $0$ to a negative one at $x_f$, so it vanishes at exactly one $\hat x$.

## Depends on

- [Alonso–Muth–Mills bid-rent gradient](amm-bid-rent-gradient.md)

## Proof depends on

- [Alonso–Muth–Mills bid-rent gradient](amm-bid-rent-gradient.md)
- [Monocentric city model](monocentric-city-model.md)

## Sources

- Wheaton, W. C. (1974). A comparative static analysis of urban spatial structure. Journal of Economic Theory 9(2), 223–237. [doi:10.1016/0022-0531(74)90068-4](https://doi.org/10.1016/0022-0531(74)90068-4)
