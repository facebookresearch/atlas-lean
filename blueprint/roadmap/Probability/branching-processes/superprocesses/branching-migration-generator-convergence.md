# Convergence of the branching–migration generator on exponentials

Let $A=(a_{ij})$ be a rate matrix on a nonempty finite set $E$ and $\gamma>0$. In the mass vector $x\in(N^{-1}\mathbb N_0)^E$ there are $Nx_i$ particles of type $i$, each of mass $1/N$. Independently, each moves from $i$ to $j\ne i$ at rate $a_{ij}$, gives birth to one additional particle of type $i$ at rate $N\gamma/2$, and dies at rate $N\gamma/2$.

For $f\in[0,\infty)^E$, write $F_f(x)=\exp(-\langle f,x\rangle)$, with $\langle f,x\rangle=\sum_i f_i x_i$. The jump generator satisfies $\mathcal L_NF_f(x)=F_f(x)\sum_i x_i b_{N,i}$, where

$$
b_{N,i}=N\sum_{j\ne i}a_{ij}\bigl(e^{(f_i-f_j)/N}-1\bigr)
       +\gamma N^2\bigl(\cosh(f_i/N)-1\bigr).
$$

On the lattice points of every compact subset of $[0,\infty)^E$, $\mathcal L_NF_f$ converges uniformly to

$$
\mathcal LF_f(x)=F_f(x)\big\langle \tfrac{\gamma}{2}f^2-Af,x\big\rangle .
$$

For strictly positive $f$ the convergence is uniform on the whole lattice, and the generators on this test are bounded uniformly in $N$ and $x$.

## Proof

A migration multiplies $F_f$ by $e^{(f_i-f_j)/N}$; a birth or death multiplies it by $e^{-f_i/N}$ or $e^{f_i/N}$, respectively. Multiplying each increment by its rate and adding over the $Nx_i$ particles gives $b_{N,i}$; an empty type contributes zero. Taylor expansion gives $N(e^{z/N}-1)\to z$ and $N^2(\cosh(z/N)-1)\to z^2/2$. The migration coefficient tends to $\sum_{j\ne i}a_{ij}(f_i-f_j)=-(Af)_i$ because the rows of $A$ sum to zero. There are only finitely many coefficients. Their maximum error is multiplied by at most $\|x\|_1 F_f(x)$, bounded on compacts. When $m=\min_i f_i>0$, this factor is at most $\|x\|_1 e^{-m\|x\|_1}\le1/(em)$ everywhere.

## Depends on

- [Finite-state rate matrices](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Exponential Laplace test](laplace-test.md)
- [The multitype diffusion generator](generator.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md)
- [The diffusion generator on exponentials](generator-laplace-test.md)

## Sources

- T. G. Kurtz and E. R. Rodrigues, [*Poisson representations of branching Markov and measure-valued branching processes*](https://arxiv.org/pdf/1104.1496), §3.1 (the displayed $C_r$ on particle configurations) and §3.4 (the generator on exponentials). Set $B=A$, $r=N$, $a=\gamma/2$ and $b=0$.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, ch. 9, §4, (4.29)–(4.31), Theorem 4.3, Remark 4.4 and (4.43), <https://www.cmat.edu.uy/~mordecki/digital-library/Ethier-Kurtz-Markov-Processes-Characterization-and-Convergence(2005).pdf>. In (4.31) take $g_i=e^{-f_i/N}$ for strictly positive $f$, replacement rate $N\gamma$ and offspring generating function $(1+z^2)/2$.
