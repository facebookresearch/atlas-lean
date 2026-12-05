# Exponential screening of a magnetic field in the London model

In the London model of a superconductor, a magnetic field parallel to the flat surface of a half-space decays inside as $B_0e^{-x/\lambda}$, with penetration depth $\lambda=\sqrt{m/(\mu_0nq^2)}$, provided the field stays bounded.

**Theorem.** Let $\mu_0,n,m>0$, $q\ne0$ and $\lambda=\sqrt{m/(\mu_0nq^2)}$. Let $b:[0,\infty)\to\mathbb R$ be continuous, twice continuously differentiable on $(0,\infty)$ and bounded, with $b(0)=B_0$, and on the half-space $x>0$ of $\mathbb R^3$ let $B=(0,0,b(x))$ and let $J$ be a continuously differentiable vector field such that

$$
\nabla\times B=\mu_0J\qquad\text{and}\qquad\nabla\times J=-\frac{nq^2}m\,B .
$$

Then for all $x\ge0$

$$
b(x)=B_0\,e^{-x/\lambda},\qquad J=\Big(0,\ \frac{B_0}{\mu_0\lambda}e^{-x/\lambda},\ 0\Big)\ \ (x>0).
$$

The second equation is the London equation, here a hypothesis of the model, not a consequence of Maxwell's equations. Feynman obtains it from the current of the macroscopic wave function with uniform density $n$ and phase constant in a suitable gauge, which gives $J=-\frac{nq^2}mA$; Ampère's law without displacement current is the first equation. The theorem is the resulting expulsion of the field from the bulk (the Meissner effect) for this geometry: the field and the screening current live in a surface layer of thickness of order $\lambda$. Without boundedness the conclusion fails, since $e^{x/\lambda}$ also solves the equations.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $B=(0,0,b(x))$ one has $\nabla\times B=(0,-b'(x),0)$, so the first equation gives $J=(0,-b'/\mu_0,0)$, and then $\nabla\times J=(0,0,-b''/\mu_0)$. The second equation becomes $b''=b/\lambda^2$ on $(0,\infty)$, whose solutions are $c_1e^{x/\lambda}+c_2e^{-x/\lambda}$; boundedness forces $c_1=0$ and continuity at $0$ gives $c_2=B_0$. The current follows from $J_y=-b'/\mu_0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6)); the source derives the proportionality of current and vector potential for the superconducting wave function and shows that the field inside a superconductor decays exponentially from the surface.
