# Exactness of Shadow Hybrid Monte Carlo

Hybrid Monte Carlo with the Metropolis test computed from a reversible shadow Hamiltonian is exact for the shadow canonical density, and reweighting by $e^{-\beta(H-\widetilde H)}$ recovers unbiased canonical averages.

Let $\rho(q,p)=(q,-p)$ on $\mathbb{R}^{2d}$ and let $\Psi:\mathbb{R}^{2d}\to\mathbb{R}^{2d}$ be a $C^1$ diffeomorphism that is volume-preserving, $|\det D\Psi|=1$, and reversible, $\rho\circ\Psi\circ\rho=\Psi^{-1}$ (for example $L$ steps of velocity Verlet). Let $\beta>0$ and let $H,\widetilde H:\mathbb{R}^{2d}\to\mathbb{R}$ be measurable and even in $p$, with $Z=\int e^{-\beta H}<\infty$ and $\widetilde Z=\int e^{-\beta\widetilde H}<\infty$; $\widetilde H$ is typically a modified Hamiltonian of the integrator. Put $\widetilde\pi(dx)=\widetilde Z^{-1}e^{-\beta\widetilde H(x)}dx$ and $\pi(dx)=Z^{-1}e^{-\beta H(x)}dx$. One shadow hybrid Monte Carlo step from $x$ is: (a) apply a momentum-refreshment kernel $S$ that leaves $\widetilde\pi$ invariant; (b) from the resulting $y$ propose $\Psi(y)$ and accept with probability $\min\{1,e^{-\beta(\widetilde H(\Psi(y))-\widetilde H(y))}\}$, otherwise move to $\rho(y)$.

Theorem. (i) The kernel of (b) equals $A$ followed by $\rho$, where $A$ is the Metropolis kernel with deterministic proposal $F=\rho\circ\Psi$; $F$ is a volume-preserving involution and $A$ satisfies detailed balance with respect to $\widetilde\pi$:

$$
\widetilde\pi(dx)\,A(x,dy)=\widetilde\pi(dy)\,A(y,dx).
$$

Hence steps (a) and (b) leave $\widetilde\pi$ invariant. (ii) For every measurable $\mathcal A$ with $\int|\mathcal A|e^{-\beta H}<\infty$,

$$
\int\mathcal A\,d\pi=\frac{\int\mathcal A\,e^{-\beta(H-\widetilde H)}\,d\widetilde\pi}{\int e^{-\beta(H-\widetilde H)}\,d\widetilde\pi}.
$$

If moreover the chain is $\widetilde\pi$-Harris recurrent, the ratio of ergodic averages of $\mathcal A\,e^{-\beta(H-\widetilde H)}$ and $e^{-\beta(H-\widetilde H)}$ along the chain converges almost surely to $\int\mathcal A\,d\pi$.

## Context

Because a symplectic integrator conserves its shadow Hamiltonian far better than the true energy, testing against the shadow Hamiltonian keeps acceptance rates high for large biomolecules and long trajectories, while reweighting removes the resulting bias.

## Depends on

None.

## Proof depends on

None.

## Expansion

Reversibility gives $F\circ F=\rho\Psi\rho\Psi=\Psi^{-1}\Psi=\mathrm{id}$, and $F$ preserves volume. For Borel sets $B,C$ the accepted-move flux is $\int\mathbf 1_B(x)\mathbf 1_C(Fx)\min\{\widetilde\rho(x),\widetilde\rho(Fx)\}\,dx$ with $\widetilde\rho\propto e^{-\beta\widetilde H}$, which is symmetric in $(B,C)$ by the substitution $x=F(z)$; the rejection part is diagonal, giving detailed balance. Since $\widetilde H$ is even in $p$, $\rho$ preserves $\widetilde\pi$, so the composite step preserves $\widetilde\pi$. Part (ii) is the identity $e^{-\beta H}=e^{-\beta(H-\widetilde H)}e^{-\beta\widetilde H}$ divided by normalizations, and the almost-sure statement is the ratio ergodic theorem for Harris recurrent chains. Needed prerequisites are Metropolis-Hastings detailed balance for deterministic involutive proposals and the change-of-variables formula; the construction of a refreshment kernel $S$ that preserves $\widetilde\pi$ (in practice a partial momentum update with its own Metropolis test) is a separate sub-lemma.

## Sources

- J. A. Izaguirre, S. S. Hampton, Shadow hybrid Monte Carlo: an efficient propagator in phase space of macromolecules, J. Comput. Phys. 200 (2004) 581-604. [doi:10.1016/j.jcp.2004.04.016](https://doi.org/10.1016/j.jcp.2004.04.016)
