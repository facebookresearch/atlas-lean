# Strict upper solution of a scalar ODE

Let $f(t,x)$ be a real scalar field with domain $U\subseteq\mathbb R^2$; its values outside $U$ play no role. Let $t_0$ and $T$ be reals. A real curve $b$ is a strict upper solution of $u^{\prime}(t)=f(t,u(t))$ on $[t_0,T)$ when, for every $t\in[t_0,T)$, the point $(t,b(t))$ lies in $U$ and $b$ has a derivative $b^{\prime}(t)$ at $t$ within $[t_0,T)$, two-sided when $t>t_0$ and from the right at $t=t_0$, with

$$b^{\prime}(t)>f(t,b(t)).$$

When $T\le t_0$ the interval $[t_0,T)$ is empty and every curve is a strict upper solution. The definition compares no initial value with another curve.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), author-hosted preliminary version of AMS Graduate Studies in Mathematics 140 (2012), §1.5, equation (1.64), p. 21, and definition (1.65), p. 24: a differentiable curve with this strict inequality on $[t_0,T)$ is a super or upper solution there, for an equation posed with $f$ on all of $\mathbb R^2$ (the case $U=\mathbb R^2$). Reading the derivative at $t_0$ from the right is this definition's convention.
