# A first-order equation for the primitive

Let $V$ be the Volterra operator, $(Vf)(x)=\int_0^x f(t)\,dt$ for $x\in[0,1]$, and let $g$ be a continuous real function on $[0,1]$. For a continuous real function $f$ on $[0,1]$, write $F_f(x)=\int_0^x \tilde f(t)\,dt$ for $x\in\mathbb R$, where $\tilde f(t)=f(\max(0,\min(t,1)))$ extends $f$ by clamping. Derivatives are taken within $[0,1]$, so they are one-sided at the endpoints.

1. If $f+Vf=g$, then $F_f$ is continuously differentiable on $[0,1]$, $F_f(0)=0$, and for every $x\in[0,1]$ the derivative of $F_f$ at $x$ is $f(x)$ and $f(x)+F_f(x)=g(x)$.
2. If $F:\mathbb R\to\mathbb R$ is continuously differentiable on $[0,1]$ with $F(0)=0$, and a continuous real function $f$ on $[0,1]$ satisfies $F'(x)=f(x)$ and $f(x)+F(x)=g(x)$ for every $x\in[0,1]$, then $f+Vf=g$ and $F(x)=Vf(x)$ for every $x\in[0,1]$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15), World Scientific, §5.3, Example 5.29, p. 104, reduction of the equation for the identity plus (5.11) to the initial value problem.
