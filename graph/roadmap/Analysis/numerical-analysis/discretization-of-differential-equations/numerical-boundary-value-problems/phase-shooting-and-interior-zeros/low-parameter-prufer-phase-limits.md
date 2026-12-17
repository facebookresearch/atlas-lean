# Low-parameter limit of the right-normalized Prüfer phase

In the [left-normalized Prüfer shooting setup](left-normalized-shooting-phase.md) on $[a,b]$, fix also an angle $\beta\in(0,\pi]$, and for each real $\lambda$ let $u_b(\lambda,\cdot)$ be the solution of $-(pu')'+qu=\lambda ru$ with right endpoint state $\bigl(u_b(\lambda,b),p(b)u_b'(\lambda,b)\bigr)=(\sin\beta,\cos\beta)$. Let $\theta_b(\lambda,x)$ be the continuous Prüfer phase of $-u_b(\lambda,\cdot)$, chosen for every $\lambda\in\mathbb R$ by the normalization

$$
-\theta_b(\lambda,b)=\pi-\beta\in[0,\pi).
$$

Then

$$
\lim_{\lambda\to-\infty}\theta_b(\lambda,x)=0
\qquad\text{for every }x\in[a,b).
$$

This is the counterpart, for the right endpoint, of the limit $\theta_a(\lambda,x)\to0$ for $x\in(a,b]$ of the [left-normalized phase](shooting-phase-at-low-parameters.md).

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)
- [Prüfer coordinates of a nonzero solution](prufer-radius-and-continuous-phase.md)

## Proof depends on

- [The shooting phase tends to zero at low parameters](shooting-phase-at-low-parameters.md): the reflection $x\mapsto a+b-x$ turns $-\theta_b$ into the left-normalized phase of the reflected equation, with left angle $\pi-\beta$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, American Mathematical Society, 2012: Section 5.5, (5.89), p. 168, Lemma 5.15, (5.90) and its proof, pp. 168–169, which treats only $\theta_a$.
