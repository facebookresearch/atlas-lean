# Conradi–Feliu–Mincheva–Wiuf Brouwer-Degree Multistationarity Criterion

For a dissipative mass-action network without boundary equilibria in a stoichiometric class, the sign of one determinant at the positive equilibria decides between a unique nondegenerate equilibrium and multistationarity, by a Brouwer degree argument.

Consider a mass-action system $\dot x=f_\kappa(x)$ on $n$ species with stoichiometric subspace $S$ of dimension $s$, and let $d=n-s$. Let $W\in\mathbb{R}^{d\times n}$ be a matrix in reduced row echelon form whose rows form a basis of $S^{\perp}$, with pivot columns $i_1<\dots<i_d$. For $c\in\mathbb{R}^d$ the stoichiometric compatibility class is $P_c=\{x\in\mathbb{R}^n_{\ge 0}:Wx=c\}$. Define $\varphi_c:\mathbb{R}^n_{\ge 0}\to\mathbb{R}^n$ by

$$
\varphi_{c,i}(x)=f_{\kappa,i}(x)\ \ (i\notin\{i_1,\dots,i_d\}),\qquad\varphi_{c,i_k}(x)=(Wx-c)_k\ \ (k=1,\dots,d).
$$

Because $Wf_\kappa=0$, the zeros of $\varphi_c$ in $\mathbb{R}^n_{\ge 0}$ are exactly the equilibria in $P_c$, and an equilibrium $x\in P_c$ is nondegenerate (the Jacobian of $f_\kappa$ restricted to $S$ is invertible) if and only if $\det J\varphi_c(x)\neq 0$, where $J\varphi_c$ is the Jacobian matrix of $\varphi_c$. The network is dissipative on $P_c$ if there is a compact set $K\subseteq P_c$ that every trajectory starting in $P_c$ eventually enters.

**Theorem.** Assume $P_c\cap\mathbb{R}^n_{>0}\neq\emptyset$, the system is dissipative on $P_c$, and $P_c$ contains no equilibria on the boundary of $\mathbb{R}^n_{\ge 0}$.

- (A) If $\mathrm{sign}\det J\varphi_c(x)=(-1)^{s}$ for every positive equilibrium $x\in P_c$, then $P_c$ contains exactly one positive equilibrium, and it is nondegenerate.
- (B) If $\mathrm{sign}\det J\varphi_c(x^{*})=(-1)^{s-1}$ for some positive equilibrium $x^{*}\in P_c$, then $P_c$ contains at least two positive equilibria, and at least three if all positive equilibria in $P_c$ are nondegenerate.

## Context

The criterion turns multistationarity into the sign of one polynomial function on the positive equilibria, which can often be studied through a monomial parametrization of the steady states, and it is the basis for identifying explicit parameter regions of multistationarity in signaling networks.

## Depends on

None.

## Proof depends on

None.

## Expansion

Dissipativity and the absence of boundary equilibria allow a homotopy from $\varphi_c$ to a map with a single, explicitly computable zero, through maps without zeros on the boundary of a suitable bounded open subset of the class, so the Brouwer degree of $\varphi_c$ on the positive part of $P_c$ equals $(-1)^{s}$. When all positive equilibria are nondegenerate, the degree equals $\sum_x\mathrm{sign}\det J\varphi_c(x)$ over the positive equilibria, which gives (A) and the three-equilibria part of (B); degenerate equilibria are handled by a local degree argument, which still forces a second equilibrium. Needed sub-lemmas: Brouwer degree theory for continuous maps on bounded open subsets of an affine space, homotopy invariance under a priori bounds, the identification of $\det J\varphi_c$ with the determinant of the Jacobian restricted to $S$ up to the fixed sign $(-1)^{s}$ convention, and the construction of the a priori bound from dissipativity.

## Sources

- C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, Identifying parameter regions for multistationarity, PLoS Comput. Biol. 13 (2017) e1005751, [doi:10.1371/journal.pcbi.1005751](https://doi.org/10.1371/journal.pcbi.1005751)
