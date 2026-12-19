# Uniform nondegeneracy of centered critic features

**Definition (Konda and Tsitsiklis, Assumption 3.2).** Let $\mathcal X$ and $\mathcal U$ be finite state and action spaces. For each policy parameter $\theta\in\mathbb R^n$, let $\eta_\theta$ be the stationary law of the state-action pair $(X,U)$ and let $\phi_\theta:\mathcal X\times\mathcal U\to\mathbb R^m$ be the critic feature map. Its centered feature map is $\hat\phi_\theta(x,u)=\phi_\theta(x,u)-\mathbb E_{\eta_\theta}[\phi_\theta(X,U)]$. The feature family is uniformly nondegenerate after centering if there is a single constant $a>0$ such that, for every $\theta\in\mathbb R^n$ and $r\in\mathbb R^m$,

$$
\mathbb E_{\eta_\theta}\big[(r^\top\hat\phi_\theta(X,U))^2\big]\ge a\|r\|_2^2,
$$

where $\|\cdot\|_2$ is the Euclidean norm.

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, §3, p. 1147, Assumption 3.2. [web.mit.edu](https://web.mit.edu/jnt/www/Papers/J094-03-kon-actors.pdf)
