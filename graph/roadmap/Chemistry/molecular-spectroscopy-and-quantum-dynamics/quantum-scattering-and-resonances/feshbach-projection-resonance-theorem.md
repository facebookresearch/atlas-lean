# Feshbach Projection-Operator Resonance Theorem

Eliminating closed channels yields an exact energy-dependent effective Hamiltonian in open-channel space; an isolated closed-channel state then contributes a pole term with exact shift and width functions, and the one-channel S-matrix factors into background times a unimodular resonant factor.

Let $H$ be self-adjoint on a Hilbert space $\mathcal{H}$, and let $P,Q$ be orthogonal projections with $P+Q=1$ that preserve the domain of $H$, with $QHP$ bounded. For $z\notin\sigma(QHQ|_{Q\mathcal{H}})$ define

$$
H_{\mathrm{eff}}(z)=PHP+PHQ\,(z-QHQ)^{-1}\,QHP .
$$

1. (Exact reduction.) For $E\in\mathbb{R}\setminus\sigma(QHQ|_{Q\mathcal{H}})$, a vector $\psi$ (eigenvector or generalized eigenfunction) satisfies $H\psi=E\psi$ if and only if $P\psi$ satisfies $H_{\mathrm{eff}}(E)P\psi=EP\psi$ and $Q\psi=(E-QHQ)^{-1}QHP\,P\psi$.

2. (Isolated resonance.) Let $\phi_s\in Q\mathcal{H}$ be a normalized eigenvector of $QHQ$ with simple eigenvalue $E_s$, put $Q'=Q-|\phi_s\rangle\langle\phi_s|$, assume $Q'HQ'$ has no spectrum near $E_s$, and let $H_{\mathrm{bg}}(E)$ be the effective Hamiltonian with $Q'$ in place of $Q$. Let $\chi_{E,c}^{\pm}$ be its energy-normalized scattering states in the open channels $c$, with on-shell background S-matrix $S_{\mathrm{bg}}(E)$, and let $W=PHQ$. Assume $E\mapsto\langle\chi_{E,c}^{+},W\phi_s\rangle$ is Hoelder continuous and square integrable. Define

    $$
    \Gamma(E)=2\pi\sum_{c}\left|\langle\chi_{E,c}^{+},W\phi_s\rangle\right|^2, \qquad \Delta(E)=\mathrm{P.V.}\int\frac{\sum_c|\langle\chi_{E',c}^{+},W\phi_s\rangle|^2}{E-E'}\,dE'+\Delta_d(E),
    $$

    with $\Delta_d$ the contribution of the discrete spectrum of the background. Then for real $E$ near $E_s$, off the zeros of $E-E_s-\Delta(E)+i\Gamma(E)/2$, the full on-shell T-matrix is the background T-matrix plus

    $$
    \frac{\langle\chi_{E,c'}^{-},W\phi_s\rangle\,\langle\phi_s,W^{\dagger}\chi_{E,c}^{+}\rangle}{E-E_s-\Delta(E)+i\Gamma(E)/2}.
    $$

3. (One open channel.) If there is a single open channel, so $S_{\mathrm{bg}}(E)$ is a unimodular scalar, then

    $$
    S(E)=S_{\mathrm{bg}}(E)\,\frac{E-E_s-\Delta(E)-i\Gamma(E)/2}{E-E_s-\Delta(E)+i\Gamma(E)/2}.
    $$

4. (Weak coupling.) If $QHP$ is replaced by $\lambda QHP$ and $\langle\phi_s,W^{\dagger}(z-H_{\mathrm{bg}})^{-1}W\phi_s\rangle$ continues analytically from $\operatorname{Im}z>0$ to a complex neighborhood of $E_s$, then for small real $\lambda$ the continued T-matrix has a pole at $z(\lambda)=E_s+\lambda^2\left(\Delta(E_s)-i\Gamma(E_s)/2\right)+o(\lambda^2)$.

## Context

The Feshbach formalism explains narrow resonances produced by closed-channel bound states, from autoionizing and predissociating molecular states to the magnetically tunable Feshbach resonances used to control ultracold atom and molecule collisions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 is block elimination: writing $H\psi=E\psi$ in $P$ and $Q$ components and solving the $Q$ equation with the resolvent gives the effective equation, and conversely. Part 2 applies Part 1 with the projection splitting $Q=Q'+|\phi_s\rangle\langle\phi_s|$, so that the full resolvent restricted to $P\mathcal{H}$ differs from the background one by a rank-one term with denominator $E-E_s-F(E+i0)$ where $F(z)=\langle\phi_s,W^{\dagger}(z-H_{\mathrm{bg}})^{-1}W\phi_s\rangle$; the Sokhotski-Plemelj formula identifies $F(E+i0)=\Delta(E)-i\Gamma(E)/2$. Part 3 uses $\chi^{+}_E=S_{\mathrm{bg}}\chi^{-}_E$ in one channel and the identity $1-i\Gamma/(x+i\Gamma/2)=(x-i\Gamma/2)/(x+i\Gamma/2)$. Part 4 is the implicit function theorem for $z-E_s-\lambda^2F(z)=0$. Prerequisites are Schur complements of unbounded operators, generalized eigenfunction expansions of the background Hamiltonian, and the Plemelj boundary-value formula.

## Sources

- H. Feshbach, Unified theory of nuclear reactions, Ann. Phys. 5, 357-390 (1958): [doi:10.1016/0003-4916(58)90007-1](https://doi.org/10.1016/0003-4916%2858%2990007-1)
- H. Feshbach, A unified theory of nuclear reactions. II, Ann. Phys. 19, 287-313 (1962): [doi:10.1016/0003-4916(62)90221-X](https://doi.org/10.1016/0003-4916%2862%2990221-X)
