# Smooth zero extension of the heat kernel off the spatial pole

For $n\ge1$, $t\in\mathbb R$ and $z\in\mathbb R^n$, define

$$
P(t,z)=
\begin{cases}
(2\pi t)^{-n/2}\exp(-|z|^2/(2t)),&t>0,\\
0,&t\le0.
\end{cases}
$$

Then $P$ is jointly $C^\infty$ on $\mathbb R\times(\mathbb R^n\setminus\{0\})$. In particular, this includes points with $t=0$ and $z\ne0$.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): for $t>0$ use $\Phi(t/2,z)$. The values at nonpositive times are prescribed separately.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): use every finite order on the indicated open set.

## Proof depends on

- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md): the single term $s^N/N!$ bounds $e^s$ from below for $s>0$. Take $s=c/t$ with $c>0$ on a neighbourhood separated from the pole.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): at a point $(0,z)$ with $z\ne0$, test the zero linear map against the remainder for each extended derivative.
- [The derivative criterion for one more order on an open set](../../../../calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md): pass from differentiability and regularity of the derivative to the next order.

## Sources

- Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego lecture notes, June 9, 2003, [Theorem 45.1, (45.3), p. 949](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=171) for the normalization, and [the opening of the proof of Corollary 45.11, p. 957](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=179) for smoothness of the extension.
