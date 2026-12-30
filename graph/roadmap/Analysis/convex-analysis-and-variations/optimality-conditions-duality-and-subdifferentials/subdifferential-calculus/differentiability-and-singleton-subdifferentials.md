# Differentiability and singleton subdifferentials

Let $E$ be a finite-dimensional real inner product space and let $f : E \to \mathbb R \cup \{+\infty\}$ be finite somewhere, with closed convex epigraph

$$
\{(y,t) \in E \times \mathbb R : f(y) \le t\}.
$$

For $x \in E$, write $\partial f(x)$ for the convex subdifferential, identifying linear functionals with vectors using the inner product. Set $\partial f(x)=\varnothing$ if $f(x)=+\infty$. Then $f$ is Fréchet differentiable at $x$ if and only if $\partial f(x)$ consists of exactly one vector. In that case

$$
\partial f(x) = \{\nabla f(x)\}.
$$

Here differentiability means that $f$ is finite on a neighborhood of $x$ and has a Fréchet derivative there at $x$. The gradient represents that derivative by $Df(x)h = \langle \nabla f(x),h\rangle$.

## Sources

- D. Drusvyatskiy, [*Convex Analysis and Nonsmooth Optimization*](https://sites.math.washington.edu/~ddrusv/crs/Math_516_2020/curr_notes.pdf#page=78), lecture notes of 10 May 2020, §3.6, Exercise 3.51, p. 74, for the equivalence and gradient formula. See §1.1, p. 1, for the space, §3.1, p. 44, for properness and convexity, §3.5, Definition 3.28, p. 61, and Exercise 3.34, p. 64, for the subdifferential convention, and the proof of Theorem 3.60, p. 80, for an application of the criterion.
