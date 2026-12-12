# Lee-Wilde patent race with flow costs

When R&D is paid as a flow until the race ends rather than as a lump sum, rivals' research becomes a strategic complement, and symmetric equilibrium investment per firm rises with the number of competitors, reversing Loury's comparative static.

**Setting.** The flow-cost stochastic patent race with $n\ge 1$ firms, prize $V>0$, fixed cost $F\ge 0$, rate $r>0$, and $h$ twice differentiable, strictly increasing, strictly concave, $h(0)=0$. Firm $i$'s payoff is

$$
\Pi_i=\frac{V\,h(x_i)-x_i}{r+h(x_i)+a_i}-F ,\qquad a_i=\sum_{j\ne i}h(x_j).
$$

Assume a unique symmetric interior equilibrium $x(n)$ with $Vh(x(n))>x(n)$ and a strict second-order condition.

**Theorem (Lee and Wilde 1980).** $x(n)$ is strictly increasing in $n$ (treating $n$ as continuous).

## Depends on

- [Stochastic patent race](stochastic-patent-race.md)

## Proof depends on

- [Stochastic patent race](stochastic-patent-race.md)

## Expansion

- The first-order condition is $G(x,a)=(Vh'(x)-1)(r+h(x)+a)-h'(x)(Vh(x)-x)=0$.
- At a solution, $Vh'-1=h'(Vh-x)/(r+h+a)>0$ because $Vh>x$, so $\partial G/\partial a=Vh'-1>0$: strategic complements.
- For fixed $a$, $G_x(x,a)=h''(x)[V(r+a)+x]\le0$, with strict decrease of $G$ by strict concavity of $h$. Thus any positive root at fixed $a$ is the unique best reply. Let $n_2>n_1$ and $x_2=x(n_2)$. Since $Vh(x_2)>x_2$, the first-order condition implies $Vh'(x_2)>1$. The symmetric expression $G(x,(n_1-1)h(x))$ is positive for small positive $x$ by concavity and $h(0)=0$, and is strictly negative at $x_2$ because $G_a(x_2,a)=Vh'(x_2)-1>0$. A root exists strictly between zero and $x_2$; it is a symmetric equilibrium at $n_1$, so uniqueness gives $x(n_1)<x_2$.

## Sources

- Tom Lee and Louis L. Wilde, Market structure and innovation: a reformulation, Quarterly Journal of Economics 94(2) (1980), 429-436: [doi:10.2307/1884551](https://doi.org/10.2307/1884551)
