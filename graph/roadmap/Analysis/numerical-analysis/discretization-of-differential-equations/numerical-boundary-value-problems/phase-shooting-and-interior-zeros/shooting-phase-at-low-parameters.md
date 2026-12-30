# The shooting phase tends to zero at low parameters

Let $a<b$, let $p\in C^1[a,b]$ and $q,r\in C[a,b]$ be real with $p,r>0$, and fix an angle $\alpha\in[0,\pi)$. Let $\theta_a(\lambda,\cdot)$ be the [left-normalized shooting phase](left-normalized-shooting-phase.md) for the parameter $\lambda$. For every $x\in(a,b]$,

$$
\theta_a(\lambda,x)>0\quad(\lambda\in\mathbb R)\qquad\text{and}\qquad\lim_{\lambda\to-\infty}\theta_a(\lambda,x)=0 .
$$

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)

## Proof depends on

- [Differential equations for the Prüfer phase and radius](phase-and-radius-differential-equations.md)
- [The Prüfer phase crosses half-turns upwards](upward-half-turn-crossings.md): the phase cannot return to zero from above.
- [Strict upper and lower solutions separate immediately from an ordered solution](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/strict-separation-from-a-solution.md): for small $\varepsilon>0$ and low parameters, the affine function that decreases from $\pi-\varepsilon$ at $a$ to $\varepsilon$ at $x$ is a strict upper solution of the phase equation.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=180), AMS Graduate Studies in Mathematics 140, §5.5, Lemma 5.15 with (5.90) and its proof, pp. 168–169, and the lower bound stated after (5.89), p. 168.
