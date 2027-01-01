# Grossman-Rossi-Hansberg productivity effect of task offshoring

In a small open economy with fixed goods prices, a uniform fall in the cost of offshoring low-skill tasks acts like low-skill-augmenting technical progress: it raises the low-skill wage and leaves the high-skill wage unchanged.

**Setting.** A small open economy produces two goods at fixed world prices using high-skill labor and low-skill labor, both in fixed supply, and is diversified. Each unit of output requires a continuum of low-skill tasks $i\in[0,1]$. Performing task $i$ abroad costs $\beta\,t(i)$ units of foreign low-skill labor at the fixed foreign wage $w^*_L>0$, where $\beta>0$ and $t:[0,1]\to[1,\infty)$ is continuously differentiable and strictly increasing. Firms offshore the tasks $i\le I$ with $w_L=\beta\,t(I)\,w^*_L$, where $I\in(0,1)$. The effective cost of the low-skill task bundle per unit is $w_L\,\Omega(I)$ with

$$
\Omega(I)=1-I+\frac{1}{t(I)}\int_0^It(i)\,di,
$$

and technologies are otherwise as in the [factor-endowment economy](competitive-factor-endowment-economy.md).

**Theorem (Grossman & Rossi-Hansberg 2008).** Assume the two zero-profit equations have a nonsingular Jacobian with respect to $(w_H,w_L\Omega(I))$ at the diversified equilibrium, and $t'(I)>0$. On the local diversified branch at fixed goods prices, $w_H$ and $w_L\Omega(I)$ then stay fixed as $\beta$ changes. Hence a fall in $\beta$ that keeps $I$ interior leaves $w_H$ unchanged and raises $w_L$ by the proportional fall in $\Omega$:

$$
\hat w_H=0,\qquad \hat w_L=-\hat\Omega>0.
$$

## Expansion

- Write unit costs of each good as functions of w_H and the effective low-skill cost w_L Omega(I), and show diversification at fixed prices pins both down.
- Compute Omega prime of I as minus t prime of I times the integral of t over t of I squared, which is negative, so offshoring more tasks lowers Omega.
- Show that a fall in beta raises the offshoring margin I at the initial wages, lowering Omega, and solve the fixed effective-cost condition for the rise in w_L.
- Determine $I$ from the equality of marginal costs $w_L=\beta\,t(I)\,w^*_L$. With $w_L\Omega(I)$ fixed it says that $\beta\,t(I)\Omega(I)$ is constant, and $t(I)\Omega(I)$ has the derivative $(1-I)t'(I)>0$, so $I$ rises as $\beta$ falls. Factor-market clearing then determines the two outputs and checks that the economy stays diversified.

## Depends on

- [Competitive constant-returns economy with factor endowments](competitive-factor-endowment-economy.md)

## Proof depends on

None.

## Sources

- [Grossman & Rossi-Hansberg (2008), Trading tasks: a simple theory of offshoring, American Economic Review](https://doi.org/10.1257/aer.98.5.1978)
