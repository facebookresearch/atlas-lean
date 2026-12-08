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

## Remarks

The source's claims beyond the statement above. R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, §21–6, Eqs. (21.23)–(21.24) and the text following: “If I use Eq. (21.21) for $\mathbf J$, I have $\nabla^2\mathbf A=\lambda^2\mathbf A$, (21.23) where $\lambda^2$ is just a new constant; $\lambda^2=\rho\,\frac{q}{\epsilon_0 mc^2}$. (21.24) We can now try to solve this equation for $\mathbf A$ and see what happens in detail. For example, in one dimension Eq. (21.23) has exponential solutions of the form $e^{-\lambda x}$ and $e^{+\lambda x}$. These solutions mean that the vector potential must *decrease* exponentially as you go from the surface into the material. (It can’t increase because there would be a blow up.) If the piece of metal is very large compared to $1/\lambda$, the field only penetrates to a thin layer at the surface—a layer about $1/\lambda$ in thickness. The entire remainder of the interior is free of field, as sketched in Fig. 21–3. This is the explanation of the Meissner effect.”

## Expansion

For $B=(0,0,b(x))$ one has $\nabla\times B=(0,-b'(x),0)$, so the first equation gives $J=(0,-b'/\mu_0,0)$, and then $\nabla\times J=(0,0,-b''/\mu_0)$. The second equation becomes $b''=b/\lambda^2$ on $(0,\infty)$, whose solutions are $c_1e^{x/\lambda}+c_2e^{-x/\lambda}$; boundedness forces $c_1=0$ and continuity at $0$ gives $c_2=B_0$. The current follows from $J_y=-b'/\mu_0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-6 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S6)); the source derives the proportionality of current and vector potential for the superconducting wave function and shows that the field inside a superconductor decays exponentially from the surface.
