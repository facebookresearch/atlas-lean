# The one-dimensional Klein–Gordon equation on the whole line

Let $m$ be a real number. The one-dimensional Klein–Gordon equation with mass $m$ on the whole line is

$$u_{tt}=u_{xx}-m^2u,$$

for an unknown real function $u(x,t)$ of position $x\in\mathbb R$ and time $t\in\mathbb R$. A *classical solution on $\mathbb R^2$* is a twice continuously differentiable function $u:\mathbb R^2\to\mathbb R$ whose second partial derivatives satisfy $u_{tt}(x,t)=u_{xx}(x,t)-m^2u(x,t)$ at every $(x,t)\in\mathbb R^2$. Its *initial displacement* is $x\mapsto u(x,0)$ and its *initial velocity* is $x\mapsto u_t(x,0)$. Only $m^2$ enters; for $m=0$ the equation is the one-dimensional wave equation with unit speed.

## Depends on

- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): $u_t$, $u_{tt}$ and $u_{xx}$ are partial derivatives along the coordinates of $\mathbb R^2$.
- [The successive derivative criterion](../../calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md): twice continuously differentiable means of class $C^2$.

## Proof depends on

None.

## Expansion

- Check this definition, in its case $m^2=4$, against Victor Ivrii, *Partial Differential Equations*, §5.3, Problem 5(d), printed p. 207.

## Sources

- [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (§5.3, Problem 5(d), printed p. 207)][ivrii2021pde], for the equation with mass coefficient $m^2=4$. The general parameter $m$ and the names of the parts are notation introduced here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217
