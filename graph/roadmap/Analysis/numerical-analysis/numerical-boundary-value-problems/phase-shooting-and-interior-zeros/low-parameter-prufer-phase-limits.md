# Low-parameter limits of the normalized Prüfer phases

In the [left-normalized Prüfer shooting setup](left-normalized-shooting-phase.md) on $[a,b]$, fix also an angle $\beta\in(0,\pi]$, and for each real $\lambda$ let $u_b(\lambda,\cdot)$ be the solution of $-(pu')'+qu=\lambda ru$ with right endpoint state $\bigl(u_b(\lambda,b),p(b)u_b'(\lambda,b)\bigr)=(\sin\beta,\cos\beta)$. Let $\theta_a(\lambda,x)$ and $\theta_b(\lambda,x)$ be the continuous Prüfer phases of $u_a(\lambda,\cdot)$ and $u_b(\lambda,\cdot)$, chosen for every $\lambda\in\mathbb R$ by the normalizations

$$
\theta_a(\lambda,a)=\alpha\in[0,\pi),
\qquad
-\theta_b(\lambda,b)=\pi-\beta\in[0,\pi).
$$

Then

$$
\lim_{\lambda\to-\infty}\theta_b(\lambda,x)=0
\qquad\text{for every }x\in[a,b),
$$

and

$$
\lim_{\lambda\to-\infty}\theta_a(\lambda,x)=0
\qquad\text{for every }x\in(a,b].
$$

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)

## Proof depends on

- [The left shooting phase increases with the parameter](order-of-the-shooting-phase-in-the-parameter.md)
- [Differential equations for the Prüfer phase and radius](phase-and-radius-differential-equations.md)

## Expansion

- Prove that, for each fixed $x\in(a,b]$, the limit of $\theta_a(\lambda,x)$ as $\lambda\to-\infty$ exists in $[0,\infty)$ (Teschl, 2012, Section 5.5, proof of Lemma 5.15, p. 168).
- Prove that, for $\lambda\in\mathbb R$, $a<T\leq b$ and the scalar phase field $F_\lambda(x,\vartheta)=p(x)^{-1}\cos^2\vartheta+(\lambda r(x)-q(x))\sin^2\vartheta$, differentiable functions $y,z:[a,T)\to\mathbb R$ satisfying $y'(x)=F_\lambda(x,y(x))$ and $z'(x)>F_\lambda(x,z(x))$ obey $y(x)<z(x)$ for every $x\in(a,T)$ whenever $y(a)\leq z(a)$ (Teschl, 2012, Section 1.5, Lemma 1.2, p. 24).
- Prove that, for each $x_0\in(a,b]$ and sufficiently small $\varepsilon>0$, the scalar phase equation admits a supersolution on $[a,x_0]$ with initial value at least $\alpha$ and terminal value $\varepsilon$ for all sufficiently negative $\lambda$ (not covered in Teschl, 2012, Section 5.5, proof of Lemma 5.15, p. 169).
- Prove that the right-normalized phase tends to zero as $\lambda\to-\infty$ at every $x\in[a,b)$ (stated without proof in Teschl, 2012, Section 5.5, Lemma 5.15, (5.90), pp. 168–169).

## Sources

Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, American Mathematical Society, 2012: Section 1.5, Lemma 1.2, p. 24; Section 5.5, (5.89), Lemma 5.15, (5.90) and its proof, pp. 168–169.
