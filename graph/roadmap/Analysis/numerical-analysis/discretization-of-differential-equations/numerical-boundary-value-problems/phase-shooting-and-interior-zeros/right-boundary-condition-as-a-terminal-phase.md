# The right boundary condition as a condition on the terminal phase

Let $u_a(\lambda,\cdot)$ be the left-normalized solution of $-(pu')'+qu=\lambda ru$ on $[a,b]$ and $\theta_a(\lambda,\cdot)$ its [left-normalized shooting phase](left-normalized-shooting-phase.md), for real $p\in C^1[a,b]$ and $q,r\in C[a,b]$ with $p,r>0$. For real $\lambda$ and $\beta$,

$$
\cos\beta\,u_a(\lambda,b)-\sin\beta\,p(b)u_a'(\lambda,b)=0
$$

if and only if $\theta_a(\lambda,b)-\beta$ is an integer multiple of $\pi$.

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)

## Proof depends on

- [Prüfer coordinates of a nonzero solution](prufer-radius-and-continuous-phase.md): the left side is the positive radius times $\sin(\theta_a(\lambda,b)-\beta)$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=180), AMS Graduate Studies in Mathematics 140, §5.5, p. 169, the criterion for an eigenfunction before Lemma 5.16; §5.4, (5.55), p. 156, for the boundary condition.
