# Wheaton closed-city comparative statics

In the closed monocentric city with absentee landlords, a larger population lowers utility, raises land rent at every occupied location and pushes out the urban boundary, while a higher commuting rate lowers utility and pulls the boundary in.

**Setting.** Take the closed-city equilibrium of the monocentric city model with linear commuting cost $T(x)=tx$, $t>0$, income $Y$, agricultural rent $R_A\ge 0$ and population $N>0$, and assume the bid rent is continuously differentiable in $(x,u,N,t)$ so that the equilibrium $(u^*,R,x_f)$ is a differentiable function of the parameters. Assume land is a normal good.

**Theorem (Wheaton 1974).**

1. Population: $\partial u^*/\partial N<0$, $\partial x_f/\partial N>0$, and $\partial R(x)/\partial N>0$ for every $x\in[0,x_f)$.
2. Commuting cost: $\partial u^*/\partial t<0$ and $\partial x_f/\partial t<0$; there is $\hat x\in(0,x_f)$ such that $R(x)$ rises for $x<\hat x$ and falls for $\hat x<x<x_f$, so the rent curve becomes steeper.

## Expansion

- Write the equilibrium as the two equations $\psi(x_f,u^*;t)=R_A$ and $\int_0^{x_f}L(x)/s(x,u^*;t)\,dx=N$ in the unknowns $(u^*,x_f)$.
- For $N$: if $u^*$ did not fall, bid rents would not rise and the city could not house more people, a contradiction; lower $u^*$ raises $\psi$ everywhere and moves the boundary out.
- For $t$: show that $u^*$ falls, so rents near the centre rise, and use the population constraint to show the boundary contracts, which forces rents near the edge to fall.

## Depends on

- [Alonso–Muth–Mills bid-rent gradient](amm-bid-rent-gradient.md)

## Proof depends on

- [Alonso–Muth–Mills bid-rent gradient](amm-bid-rent-gradient.md)
- [Monocentric city model](monocentric-city-model.md)

## Sources

- Wheaton, W. C. (1974). A comparative static analysis of urban spatial structure. Journal of Economic Theory 9(2), 223–237. [doi:10.1016/0022-0531(74)90068-4](https://doi.org/10.1016/0022-0531(74)90068-4)
