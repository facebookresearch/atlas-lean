# Reduced-form dynamic optimization model

The reduced-form model is the common abstract frame of discrete-time optimal growth: a state space, a feasibility correspondence, a one-period return on feasible state pairs and a discount factor, with programs ranked by their discounted sums of returns.

**Setting.** Let $X\subseteq\mathbb{R}^n_+$ be a nonempty set of states and let $\beta\in(0,1)$ be a discount factor.

**Definition (Reduced-form model).** A reduced-form dynamic optimization model is a quadruple $(X,\Gamma,u,\beta)$ where $\Gamma:X\rightrightarrows X$ is a nonempty-valued feasibility correspondence with graph

$$
\Omega=\{(x,y)\in X\times X:\ y\in\Gamma(x)\},
$$

and $u:\Omega\to\mathbb{R}$ is the return function. A program from $x_0\in X$ is a sequence $(x_t)_{t\ge0}$ with $x_{t+1}\in\Gamma(x_t)$ for every $t\ge0$. Its value is

$$
U\big((x_t)\big)=\limsup_{T\to\infty}\sum_{t=0}^{T}\beta^{t}u(x_t,x_{t+1})
$$

with values in $[-\infty,+\infty]$. The value function is $V(x_0)=\sup U\big((x_t)\big)$ over all programs from $x_0$. A program $(x^*_t)$ from $x_0$ is optimal if $U\big((x^*_t)\big)$ is finite and

$$
U\big((x^*_t)\big)\ge\limsup_{T\to\infty}\sum_{t=0}^{T}\beta^{t}u(x_t,x_{t+1})
$$

for every program $(x_t)$ from $x_0$. The policy correspondence is $G(x)=\{y\in\Gamma(x):\ V(x)=u(x,y)+\beta V(y)\}$.

**Conventions.** A program is interior if $(x_t,x_{t+1})$ lies in the interior of $\Omega$ for every $t$. When $u$ is differentiable, $D_1u$ and $D_2u$ denote its gradients with respect to the current state $x$ and the next state $y$. The undiscounted variant takes $\beta=1$ and ranks programs by an overtaking criterion instead of $U$.

## Depends on

- [Discounted dynamic programming problem](../../recursive-dynamic-programming/discounted-dynamic-programming-problem.md)

## Proof depends on

None.

## Sources

- [Kamihigashi, Necessity of transversality conditions for infinite horizon problems, Econometrica 69 (2001)](https://doi.org/10.1111/1468-0262.00227)
- [Boldrin and Montrucchio, On the indeterminacy of capital accumulation paths, Journal of Economic Theory 40 (1986)](https://www.sciencedirect.com/science/article/pii/0022053186900050)
