# Smoothness of the zero-extended heat kernel away from its pole

For $x\in\mathbb R^n$ and $t\in\mathbb R$, set

$$
K(t,x)=\begin{cases}
 (2\pi t)^{-n/2}\exp(-|x|^2/(2t)),&t>0,\\
 0,&t\le0.
\end{cases}
$$

Then $K$ is jointly $C^\infty$ in time and space on $(\mathbb R\times\mathbb R^n)\setminus\{(0,0)\}$. In particular the smoothness includes points $(0,x)$ with $x\ne0$.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fundamental solution of the heat equation](../heat-kernel.md): only on $t>0$, use the linked kernel at time $t/2$; the definition here prescribes zero for all nonpositive times.

## Proof depends on

- [Time derivative of the heat kernel](../has-deriv-at-heat-kernel-time.md): the positive-time derivative after matching the time scale.
- [Derivative of the Gaussian](../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md)

## Expansion

Attach the decay of all positive-time Gaussian derivatives as $t\downarrow0$ locally away from $x=0$, needed for the zero extension in Driver’s proof of Corollary 45.11, p. 957 (derivative structure in the proof of Proposition 45.4, p. 952).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=178), UC San Diego lecture notes, June 9, 2003, §45.2, proof of Corollary 45.11, first sentence, printed p. 957; Chapter 45, (45.3), p. 949, for the positive-time normalization.

## Related topics

- [Heat Kernel cont Diff](../one-dimensional-heat-kernel-derivatives-and-domi/heat-kernel-cont-diff.md): smoothness only in the spatial variable at a fixed time on the real line.
