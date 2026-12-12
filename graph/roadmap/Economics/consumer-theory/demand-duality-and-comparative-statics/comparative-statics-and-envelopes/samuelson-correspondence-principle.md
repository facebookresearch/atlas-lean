# Samuelson correspondence principle

In a single market whose price adjusts in the direction of excess demand, local stability of a regular equilibrium forces the equilibrium price to move in the same direction as the excess-demand shift. Stability thus signs comparative statics.

**Setting.** Let $E:I\times A\to\mathbb{R}$ be continuously differentiable, with $I,A\subseteq\mathbb{R}$ open intervals, and consider price dynamics $\dot p=k\,E(p,\alpha)$ with $k>0$. Let $E(p^*,\alpha_0)=0$ with $E_p(p^*,\alpha_0)\ne 0$.

**Theorem (Samuelson 1941).** $p^*$ is locally asymptotically stable for $\alpha=\alpha_0$ if and only if $E_p(p^*,\alpha_0)<0$. In that case there is a $C^1$ equilibrium branch $p^*(\alpha)$ near $\alpha_0$ with $p^*(\alpha_0)=p^*$ and

$$
\frac{dp^*}{d\alpha}(\alpha_0)=-\frac{E_\alpha(p^*,\alpha_0)}{E_p(p^*,\alpha_0)},\qquad \operatorname{sign}\frac{dp^*}{d\alpha}(\alpha_0)=\operatorname{sign}E_\alpha(p^*,\alpha_0).
$$

**Proof idea.** Near a regular zero, $E(p,\alpha_0)$ has the sign of $E_p(p^*,\alpha_0)(p-p^*)$, so the flow moves toward $p^*$ exactly when $E_p<0$. The implicit function theorem gives the branch and the derivative formula, and $E_p<0$ fixes the sign.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Samuelson (1941), The Stability of Equilibrium: Comparative Statics and Dynamics, Econometrica 9, 97–120](https://doi.org/10.2307/1906872)
