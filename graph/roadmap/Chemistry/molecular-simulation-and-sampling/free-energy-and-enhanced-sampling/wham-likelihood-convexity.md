# Convexity of the WHAM Likelihood and Convergence of the Self-Consistent Iteration

The weighted histogram analysis equations are the stationarity conditions of a convex negative profile log-likelihood in the window free energies, so their solution is unique up to a constant, the self-consistent iteration converges to it, and one-sample bins give the MBAR equations.

Let there be $K\ge1$ biased windows and $L\ge1$ histogram bins. Window $k$ contributes $n_{kl}\ge0$ counts to bin $l$, with $N_k=\sum_ln_{kl}\ge1$; put $M_l=\sum_kn_{kl}$, $N=\sum_kN_k$ and $\mathcal L=\{l:M_l>0\}$. Let $c_{kl}=e^{-\beta w_k(l)}$ be the bias factors, assumed positive for all $k$ and all $l\in\mathcal L$, and for $f\in\mathbb{R}^K$ let $D_l(f)=\sum_kN_ke^{f_k}c_{kl}$. The WHAM equations for the window free energies $f$ and unbiased bin weights $p$ are

$$
p_l=\frac{M_l}{D_l(f)}\quad(l\in\mathcal L),\qquad e^{-f_k}=\sum_{l\in\mathcal L}c_{kl}\,p_l\quad(k=1,\dots,K).
$$

Let $A(f)=\sum_{l\in\mathcal L}M_l\log D_l(f)-\sum_kN_kf_k$; up to an additive constant, $A$ is minus the multinomial log-likelihood of the counts maximized over the unbiased bin weights.

(a) $A$ is convex, $A(f+t\mathbf 1)=A(f)$ for $t\in\mathbb{R}$, and $A$ is strictly convex and coercive on $\{\sum_kf_k=0\}$. Its critical points are exactly the $f$ solving the WHAM equations, so the WHAM solution exists and is unique up to adding a multiple of $\mathbf 1$ to $f$ (and the corresponding rescaling of $p$).

(b) For any $f^{(0)}\in\mathbb{R}^K$ the self-consistent iteration

$$
f^{(t+1)}_k=-\log\sum_{l\in\mathcal L}\frac{c_{kl}\,M_l}{D_l(f^{(t)})}
$$

satisfies $A(f^{(t+1)})\le A(f^{(t)})$, with equality only if $f^{(t)}$ solves the WHAM equations, and $f^{(t)}_i-f^{(t)}_j\to f^\star_i-f^\star_j$ for all $i,j$, where $f^\star$ is any WHAM solution.

(c) If every occupied bin $l$ contains a single sample point $x_l$, so $M_l=1$, and $c_{kl}=e^{-\beta w_k(x_l)}$, then the WHAM equations for $f$ coincide with the MBAR equations for the reduced potentials $u_k=\beta(U+w_k)$, because the factor $e^{-\beta U(x_l)}$ cancels.

## Context

WHAM is the classical way to combine umbrella-sampling windows into one free-energy profile; convexity makes its answer unique and justifies replacing the slow fixed-point iteration by any convex optimizer, while the single-sample limit identifies MBAR as binless WHAM.

## Depends on

- [Uniqueness, Consistency and Asymptotic Efficiency of MBAR](mbar-uniqueness-efficiency.md)

## Proof depends on

- [Uniqueness, Consistency and Asymptotic Efficiency of MBAR](mbar-uniqueness-efficiency.md)

## Expansion

Convexity holds because each $\log D_l$ is a log-sum-exp of affine functions; the Hessian kernel is spanned by $\mathbf 1$ since all $c_{kl}N_k>0$, and coercivity on the hyperplane follows from the asymptotic slope $N\max_kv_k-\sum_kN_kv_k>0$ for nonconstant $v$. The derivative $\partial_kA=N_ke^{f_k}\sum_lc_{kl}M_l/D_l-N_k$ vanishes exactly at WHAM solutions. For (b), concavity of $\log$ gives the majorizer $A(f)\le A(f^{(t)})+\sum_lM_l\big(D_l(f)/D_l(f^{(t)})-1\big)-\sum_kN_k(f_k-f^{(t)}_k)$ with equality at $f^{(t)}$; this majorizer is separable and strictly convex in $f$, and its unique minimizer is exactly $f^{(t+1)}$, so the iteration is a majorize-minimize scheme. Since the iteration commutes with adding constants, compactness of sublevel sets modulo constants, continuity of the update and uniqueness of the stationary point give convergence by a Zangwill-type argument; (c) is direct substitution into the MBAR equations. The prerequisites are convex analysis on quotients, a global convergence lemma for descent maps, and the MBAR equation format.

## Sources

- S. Kumar, J. M. Rosenberg, D. Bouzida, R. H. Swendsen, P. A. Kollman, The weighted histogram analysis method for free-energy calculations on biomolecules. I. The method, J. Comput. Chem. 13 (1992) 1011-1021. [doi:10.1002/jcc.540130812](https://doi.org/10.1002/jcc.540130812)
- F. Zhu, G. Hummer, Convergence and error estimation in free energy calculations using the weighted histogram analysis method, J. Comput. Chem. 33 (2012) 453-465. [doi:10.1002/jcc.21989](https://doi.org/10.1002/jcc.21989)
- A. M. Ferrenberg, R. H. Swendsen, Optimized Monte Carlo data analysis, Phys. Rev. Lett. 63 (1989) 1195-1198. [doi:10.1103/PhysRevLett.63.1195](https://doi.org/10.1103/PhysRevLett.63.1195)
