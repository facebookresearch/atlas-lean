# Regular Sturm–Liouville equation

Let $a<b$ be real numbers and let $p,q,r:\mathbb R\to\mathbb R$ be real coefficients with $p\in C^1[a,b]$, $q,r\in C[a,b]$, and $p(x)>0$ and $r(x)>0$ for every $x\in[a,b]$. For $z\in\mathbb C$, the regular Sturm–Liouville equation with parameter $z$ is the condition on a state $(y,w)$ of complex-valued functions $y,w:\mathbb R\to\mathbb C$ that holds exactly when

- $y\in C^2[a,b]$;
- $w(x)=p(x)\,y'(x)$ for every $x\in[a,b]$, where at the endpoints $y'$ is the derivative within $[a,b]$; and
- for every $x$ with $a<x<b$,

$$
-(p y')'(x)+q(x)\,y(x)=z\,r(x)\,y(x),\qquad y'(x)=\frac{w(x)}{p(x)},\qquad w'(x)=\bigl(q(x)-z\,r(x)\bigr)\,y(x).
$$

Derivatives are taken with respect to the real variable $x$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.3, (5.43)–(5.45), p. 153.
