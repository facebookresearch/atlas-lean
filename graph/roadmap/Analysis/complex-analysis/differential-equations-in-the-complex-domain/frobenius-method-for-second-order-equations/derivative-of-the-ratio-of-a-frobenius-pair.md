# The derivative of the ratio of a Frobenius pair

Let $\rho>0$, let $\alpha_1,\alpha_2,c\in\mathbb C$ with $\operatorname{Re}\alpha_1\ge\operatorname{Re}\alpha_2$, and let $h_1,h_2$ be holomorphic on $|z|<\rho$ with $h_1(0)=h_2(0)=1$. On the slit disc $0<|z|<\rho$, $z\notin(-\infty,0]$, with the principal branch, put

$$
y_1=z^{\alpha_1}h_1(z),\qquad y_2=z^{\alpha_2}h_2(z)+c\,y_1(z)\log z ,
$$

and suppose $c=0$ if $\alpha_1-\alpha_2\notin\mathbb Z_{\ge0}$ and $c\ne0$ if $\alpha_1=\alpha_2$. Then there are $\beta\in\mathbb C$, $0<\delta\le\rho$ and $k$ holomorphic on $|z|<\delta$ with $k(0)\ne0$ such that

$$
\Bigl(\frac{y_2}{y_1}\Bigr)'(z)=z^{\beta}k(z)\qquad(0<|z|<\delta,\ z\notin(-\infty,0]).
$$

Consequently the logarithmic derivative of $(y_2/y_1)'$ and $y_1'/y_1$ have at most simple poles at $0$, and $y_1''/y_1$ has at most a double pole.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex differentiability.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.2, proof of Theorem 4.6, p. 122 (the derivative of the quotient of the two solutions is a power of $z$ times a function analytic near $0$), with the forms (4.48)–(4.49), pp. 119–120.
