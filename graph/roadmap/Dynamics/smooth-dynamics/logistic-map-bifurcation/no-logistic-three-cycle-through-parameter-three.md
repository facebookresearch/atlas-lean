# No logistic three-cycle through parameter three

**Lemma (Teschl, §11.2, p. 295, after (11.7)).** For $0\le\mu\le3$, the logistic map $L_\mu:[0,1]\to[0,1]$ given by $L_\mu(x)=\mu x(1-x)$ has no orbit of least period three. That is, no $x\in[0,1]$ returns to itself on the third application of $L_\mu$ without returning on either of the first two.

## Depends on

- [Logistic Map](logistic-map.md)

## Proof depends on

- [Geometric decay of logistic iterates below parameter one](geometric-decay-below-one.md): For $0\le\mu<1$, every orbit converges to $0$, so no point has least period three.
- [Limits of logistic iterates for $1<r\le 3$](limits-above-one-through-three.md): For $1<\mu\le3$, every orbit starting in $(0,1)$ converges to the positive fixed point, so it cannot cycle through three distinct points. The endpoints give no three-cycle either: $0$ is fixed and $1$ maps to $0$.

At $\mu=1$, $L_1(x)=x-x^2<x$ for $x\in(0,1]$. A positive starting point drops strictly on the first step, and the orbit never increases thereafter, so it cannot return to its starting point. The remaining point, $0$, is fixed.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=306), AMS GSM 140, author’s preliminary version, §11.2, p. 295, paragraph immediately after (11.7), for the exclusion; §10.2, p. 283, for convergence when $0\le\mu<1$; §10.1, pp. 280–281, (10.8) and the discussion at $\mu=1$, and §10.2, p. 284, Problem 10.3, for the case $\mu=1$; §11.1, pp. 292–293, (11.3)–(11.4) and the surrounding argument, for convergence when $1<\mu\le3$; §10.1, p. 280, (10.8) and the following discussion, for the interval map; §10.2, p. 282, (10.12) and the following definition of prime period, for least return.
