# Clark-Munro modified golden rule for renewable resources

For a renewable stock harvested at a linear revenue rate, the optimal steady stock equates the own rate of return of the resource, adjusted for stock-dependent costs, to the discount rate, and is reached by a most rapid approach path.

**Setting.** Use the renewable stock model with initial stock $x_0\in(0,K]$, discount rate $\delta>0$, and $p>c(x)$ on $[0,K]$. The owner maximizes $\int_0^\infty e^{-\delta t}(p-c(x_t))h_t\,dt$ over admissible harvests. From $x_0=0$ the stock is absorbing, and the approach-to-$x^*$ conclusion is not asserted. Define

$$
Z(x)=F'(x)-\frac{c'(x)F(x)}{p-c(x)}-\delta
$$

on the set where $p>c(x)$. Assume there is $x^*\in(0,K)$ with $p>c(x^*)$ such that $Z>0$ on $(0,x^*)$ and $Z<0$ on $(x^*,K)$, wherever $p>c$.

**Theorem (Clark and Munro 1975).** The optimal steady stock is $x^*$, the unique solution in $(0,K)$ of

$$
F'(x^*)-\frac{c'(x^*)F(x^*)}{p-c(x^*)}=\delta.
$$

The optimal policy is the most rapid approach path: $h_t=h_{\max}$ while $x_t>x^*$, $h_t=0$ while $x_t<x^*$, and $h_t=F(x^*)$ once $x_t=x^*$.

## Expansion

- Substitute $h=F(x)-\dot x$ to write the objective as $\int e^{-\delta t}[M(x)+N(x)\dot x]dt$ with $M=(p-c)F$ and $N=-(p-c)$.
- Integrate the $\dot x$ term by parts to reduce the objective to a constant plus $\int e^{-\delta t}\Phi(x_t)\,dt$ with $\Phi'(x)=(p-c(x))Z(x)$.
- The sign hypothesis makes $\Phi$ single peaked at $x^*$, so steering to $x^*$ as fast as possible is optimal.
- Feasibility of the approach uses $h_{\max}>\max F$.

## Depends on

- [Renewable stock with harvest dynamics](renewable-stock-harvest-dynamics.md)

## Proof depends on

None.

## Sources

- [Clark and Munro (1975), The economics of fishing and modern capital theory: A simplified approach, Journal of Environmental Economics and Management 2, 92-106](https://doi.org/10.1016/0095-0696(75)90002-9)
