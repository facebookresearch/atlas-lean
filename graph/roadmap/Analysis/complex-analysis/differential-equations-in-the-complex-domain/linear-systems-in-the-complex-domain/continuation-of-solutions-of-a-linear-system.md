# Solutions of a linear system continue along every curve

Let $\Omega\subseteq\mathbb C$ be a domain and let $A:\Omega\to\mathbb C^{n\times n}$ and $b:\Omega\to\mathbb C^n$ be holomorphic. Let $D_0\subseteq\Omega$ be an open disc centred at $z_0$, let $w$ be a holomorphic solution of $w'=A(z)w+b(z)$ on $D_0$, and let $\gamma:[0,1]\to\Omega$ be a curve with $\gamma(0)=z_0$. Then each component of $w$, as a function element on $D_0$, admits analytic continuation along $\gamma$, through function elements that are the corresponding components of solutions of the same system on open discs contained in $\Omega$.

## Depends on

- [Analytic continuation along a curve](../../analytic-function-spaces/analytic-continuation-and-monodromy/analytic-continuation-along-a-curve.md)
- [Analytic initial-value problem in the complex domain](../analytic-initial-value-problem.md)

## Proof depends on

- [Solutions of a linear system on a whole disc](linear-system-on-a-disc.md): around each point of $\gamma$ there is a solution on a disc whose radius does not depend on the initial value.
- [Analytic continuation by a chain of discs](../../analytic-function-spaces/analytic-continuation-and-monodromy/continuation-by-a-chain-of-discs.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, read in the [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf) (page numbers from that version): §4.3, proof of Theorem 4.7, p. 130 (a solution exists around each point of the path on a ball whose radius is independent of the initial condition and of the point, and the value at the end of the path is defined by analytic continuation along it).
