# Resonance poles of the first Kuramoto mode

Let $K>0$. Take $g$ to be the standard Gaussian density or an even, bounded rational probability density strictly decreasing on $[0,\infty)$. Use the same letter for its meromorphic extension. For the first-mode function $D$ define

$$
D_+(\lambda)=
\begin{cases}
D(\lambda),&\operatorname{Re}\lambda>0,\\
\displaystyle\lim_{x\downarrow0}D(x+\lambda),&\operatorname{Re}\lambda=0,\\
D(\lambda)+2\pi g(-i\lambda),&\operatorname{Re}\lambda<0.
\end{cases}
$$

A resonance pole is a point $\lambda$ with $\operatorname{Re}\lambda\le 0$ where $D_+$ is finite and $1-(K/2)D_+(\lambda)=0$. The boundary value is taken from the right; substituting into the ordinary integral for $D$ on the imaginary axis is not the definition.

## Depends on

- [Linear operators for Kuramoto phase modes](kuramoto-mode-operators.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), (3.11), (4.7), (4.11), Definition 4.3 and §§4.2–4.3.
