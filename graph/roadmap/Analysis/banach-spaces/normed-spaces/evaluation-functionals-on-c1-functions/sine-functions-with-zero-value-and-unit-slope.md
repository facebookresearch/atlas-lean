# Sine functions with zero value and unit slope at a point

Fix $a\in[0,1]$ and a real $j>0$, and define $f_j\colon[0,1]\to\mathbb R$ by

$$
f_j(x)=\frac{\sin(j(x-a))}{j}.
$$

Then $f_j$ is continuously differentiable on $[0,1]$, with one-sided derivatives at the endpoints, and $f_j'(x)=\cos(j(x-a))$. Moreover

$$
f_j(a)=0,\qquad f_j'(a)=1,\qquad \|f_j\|_\infty\le\frac1j,\qquad \|f_j'\|_\infty=1,
$$

where $\|g\|_\infty=\max_{x\in[0,1]}|g(x)|$. Hence $N(f_j)=\|f_j\|_\infty+\|f_j'\|_\infty\le1+1/j$, and $\|jf_j\|_\infty\le1$ while $(jf_j)'(a)=j$. Read as complex-valued functions, the $f_j$ have the same properties.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- $C^1([0,1])$ with the norm $\|f\|_\infty+\|f'\|_\infty$ (one-sided derivatives at the endpoints).
- [Supremum norm of a continuous map on a compact space](../two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/supremum-norm.md): the uniform norm $\|g\|_\infty$ of a continuous function on $[0,1]$.

## Proof depends on

- [Complex derivative of sine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): with the real affine map $x\mapsto j(x-a)$ as inner function.
- [The linear part is the derivative](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md): the real affine inner map $x\mapsto j(x-a)$ has derivative $j$.
- [Fréchet derivative under a constant scalar action](../../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/constant-action.md): dividing by the constant $j$, and multiplying by $j$ for $jf_j$.
- [Complex sine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md): on real arguments complex sine is real sine, with $\sin0=0$.
- [Complex cosine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md): on real arguments complex cosine is real cosine, with $\cos0=1$.
- [Sum of squares of complex sine and cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md): restricted to the real axis, $\sin^2t+\cos^2t=1$ gives $|\sin t|\le1$ and $|\cos t|\le1$.

## Expansion

- Formalize the four properties of $f_j$, derived here.

## Sources

- Derived here.
