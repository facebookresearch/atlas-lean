# Local convexity of the flow of a scalar ODE

This page concerns the time-$\omega$ flow of an autonomous scalar differential equation whose right-hand side is positive on an interval and vanishes at its right end. It asks when this flow, as a function of the initial value, is convex or concave near a given initial value.

**Setting.** Let $\omega>0$. For an autonomous scalar equation $X' = h(X)$, the time-$\omega$ flow $\varphi_\omega$ maps $X_0$ to the value at time $\omega$ of the solution of $X'=h(X)$ with $X(0)=X_0$. Here $h'$ is the derivative of $h$, and $\varphi_\omega'$ is the derivative of $\varphi_\omega$ with respect to $X_0$.

**Theorem (convexity of the flow).** Let $X' = h(X)$ with $h$ continuously differentiable on $[a,b]$, positive on $[a,b)$ and $h(b) = 0$, and let $\varphi_\omega$ be its time-$\omega$ flow. For $X_0 \in (a,b)$, if $h'(\varphi_\omega(X_0)) - h'(X_0) > 0$ (resp. $< 0$), then $\varphi_\omega$ is convex (resp. concave) on a neighborhood of $X_0$. (Indeed $\varphi_\omega'(X_0) = h(\varphi_\omega(X_0))/h(X_0)$, whose derivative has the sign of $h'(\varphi_\omega(X_0)) - h'(X_0)$.)

## Expansion

Convexity is proved by approximating $h$ with piecewise-affine functions, for which the flow is explicit (piecewise exponential), and comparing the exponential rates at the start and end of the trajectory.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 4, Theorem 1, <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
