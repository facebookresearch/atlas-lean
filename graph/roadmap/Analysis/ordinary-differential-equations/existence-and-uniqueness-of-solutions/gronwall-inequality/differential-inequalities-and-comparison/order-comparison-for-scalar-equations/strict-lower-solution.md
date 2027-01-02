# Strict lower solution of a scalar ODE

Let $f(t,x)$ be a real scalar field with domain $U\subseteq\mathbb R^2$; its values outside $U$ play no role. Let $t_0$ and $T$ be reals. A real curve $a$ is a strict lower solution of $u^{\prime}(t)=f(t,u(t))$ on $[t_0,T)$ when, for every $t\in[t_0,T)$, the point $(t,a(t))$ lies in $U$ and $a$ has a derivative $a^{\prime}(t)$ at $t$ within $[t_0,T)$, two-sided when $t>t_0$ and from the right at $t=t_0$, with

$$a^{\prime}(t)<f(t,a(t)).$$

When $T\le t_0$ the interval $[t_0,T)$ is empty and every curve is a strict lower solution. The definition compares no initial value with another curve.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), author-hosted preliminary version of AMS Graduate Studies in Mathematics 140 (2012), §1.5, equation (1.64), p. 21, and definition (1.66), p. 24: a differentiable curve with this strict inequality on $[t_0,T)$ is a sub or lower solution there, for an equation posed with $f$ on all of $\mathbb R^2$ (the case $U=\mathbb R^2$). Reading the derivative at $t_0$ from the right is this definition's convention.
