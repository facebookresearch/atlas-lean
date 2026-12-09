# Crooks fluctuation theorem

Let $S$ be a finite set of states with an involution
$s \mapsto \bar s$, let $\rho_F$ and $\rho_R$ be probability vectors on $S$ with positive entries,
and let $M_0, \dots, M_{n-1}$ and $M^R_0, \dots, M^R_{n-1}$ be stochastic matrices on $S$, for the
forward and the time-reversed protocol. For a path $x = (x_0, \dots, x_n)$ write
$\bar x(-t) = (\bar x_n, \dots, \bar x_0)$ for its time reversal,
$P_F[x] = \rho_F(x_0) \prod_i M_i(x_i, x_{i+1})$ and
$P_R[x] = \rho_R(x_0) \prod_i M^R_i(x_i, x_{i+1})$. Let $\beta \in \mathbb R$, and let $Q_F$ and
$Q_R$ be real functions of paths, the heats of the two protocols, with $Q_R[\bar x(-t)] = -Q_F[x]$
and $\prod_i M_i(x_i, x_{i+1}) = e^{-\beta Q_F[x]} \prod_i M^R_i(\bar x_{n-i}, \bar x_{n-i-1})$ for
every path $x$ (microscopic reversibility). Write
$\omega_F[x] = \ln \rho_F(x_0) - \ln \rho_R(\bar x_n) - \beta Q_F[x]$ and
$\omega_R[x] = \ln \rho_R(x_0) - \ln \rho_F(\bar x_n) - \beta Q_R[x]$. Then for every real $\omega$,

$$\sum_{x : \omega_F[x] = \omega} P_F[x] = e^{\omega} \sum_{y : \omega_R[y] = -\omega} P_R[y],$$

that is, $P_F(+\omega) = e^{\omega} P_R(-\omega)$.

Source claims: G. E. Crooks (1999), Section I: "In this paper we will derive the following, somewhat
generalized, version of this theorem for stochastic microscopically reversible dynamics:
$P_F(+\omega)/P_R(-\omega) = e^{+\omega}$." Section II: "To allow this comparison of forward and
reverse processes we will require that the entropy production is odd under a time reversal, i.e.,
$\omega_F = -\omega_R$, for the process under consideration. This condition is equivalent to
requiring that the final distribution of the forward process, $\rho_F(x_{+\tau})$, is the same
(after a time reversal) as the initial phase-space distribution of the reverse process,
$\rho_R(\bar x_{+\tau})$, and vice versa".

## Sources

- G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, arXiv:cond-mat/9901352v4: the identity generalises Eq. (2), derived in Section II from Eqs. (5)–(7), which states it for the entropy production of Eq. (6) when the reverse process starts in the time reversal of the forward process's final distribution, and vice versa; the source does not state it for arbitrary positive $\rho_F$, $\rho_R$.
