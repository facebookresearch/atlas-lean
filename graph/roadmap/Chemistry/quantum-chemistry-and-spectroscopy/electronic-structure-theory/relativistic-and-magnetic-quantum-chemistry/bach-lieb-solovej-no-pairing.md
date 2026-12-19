# Bach-Lieb-Solovej No-Pairing Theorem for Generalized Hartree-Fock

For fermions with pointwise nonnegative pair interaction, minimizing the generalized Hartree-Fock energy over all quasi-free states with $N$ particles on average gives the same infimum as ordinary Hartree-Fock over Slater determinants, so pairing never lowers the energy.

Let $(X,dx)$ be a $\sigma$-finite measure space, $\mathfrak{h}=L^2(X)$, $T$ a self-adjoint operator on $\mathfrak{h}$ bounded below, and $V:X\times X\to[0,\infty]$ measurable with $V(x,y)=V(y,x)$. A generalized one-particle density matrix is a pair $(\gamma,\alpha)$ of operators on $\mathfrak{h}$ with $\gamma$ trace class, $\gamma=\gamma^{*}$, $\alpha$ Hilbert-Schmidt with kernel $\alpha(x,y)=-\alpha(y,x)$, such that

$$
0\le\Gamma=\begin{pmatrix}\gamma&\alpha\\ \alpha^{*}&1-\bar\gamma\end{pmatrix}\le 1\quad\text{on }\mathfrak{h}\oplus\mathfrak{h},
$$

where $\bar\gamma$ has kernel $\overline{\gamma(x,y)}$. Writing $\gamma=\sum_j\lambda_j|\phi_j\rangle\langle\phi_j|$ and $\gamma(x,y)=\sum_j\lambda_j\phi_j(x)\overline{\phi_j(y)}$, $\rho_\gamma(x)=\gamma(x,x)$, the generalized Hartree-Fock energy is

$$
\mathcal{E}(\gamma,\alpha)=\operatorname{tr}(T\gamma)+\frac12\iint V(x,y)\big[\rho_\gamma(x)\rho_\gamma(y)-|\gamma(x,y)|^2\big]\,dx\,dy+\frac12\iint V(x,y)\,|\alpha(x,y)|^2\,dx\,dy,
$$

defined in $(-\infty,+\infty]$ whenever $\operatorname{tr}(T\gamma)$ is defined via the form of $T$.

**Theorem.** For every integer $N\ge 1$ with $N\le\dim\mathfrak{h}$,

$$
\inf\big\{\mathcal{E}(\gamma,\alpha):\ (\gamma,\alpha)\text{ admissible},\ \operatorname{tr}\gamma=N\big\}=\inf\big\{\mathcal{E}(\gamma,0):\ \gamma=\gamma^2=\gamma^{*},\ \operatorname{tr}\gamma=N\big\}.
$$

## Context

Hartree-Fock-Bogoliubov theory adds pairing amplitudes to Hartree-Fock and is essential for superconductivity and nuclear structure. This theorem shows that for purely repulsive interactions, as between electrons, the extra freedom of pairing yields no energy gain, justifying number-conserving Hartree-Fock in quantum chemistry.

## Depends on

None.

## Proof depends on

None.

## Expansion

If $(\gamma,\alpha)$ is admissible then so is $(\gamma,0)$, because $0\le\Gamma\le 1$ forces $0\le\gamma\le 1$, and the pairing term $\frac12\iint V|\alpha|^2$ is nonnegative since $V\ge 0$; hence $\mathcal{E}(\gamma,\alpha)\ge\mathcal{E}(\gamma,0)$ with the same trace. It remains to show that the Hartree-Fock functional over $0\le\gamma\le 1$ with $\operatorname{tr}\gamma=N$ has the same infimum as over rank-$N$ projections, which is Lieb's variational principle: given non-projection $\gamma$, one moves weight between two fractional occupation numbers along a direction in which the functional is concave, using that $|\gamma(x,y)|^2\le\rho_\gamma(x)\rho_\gamma(y)$ and $V\ge 0$. Iterating, or using an extreme-point argument, reaches a projection without increasing the energy. Prerequisites are the characterization of admissible $(\gamma,\alpha)$ by $\alpha\alpha^{*}\le\gamma(1-\gamma)$, Lieb's variational principle for repulsive interactions, and lower semicontinuity of the energy on trace-class operators.

## Sources

- [V. Bach, E. H. Lieb and J. P. Solovej, Generalized Hartree-Fock theory and the Hubbard model, J. Stat. Phys. 76 (1994) 3-89](https://doi.org/10.1007/BF02188656)
