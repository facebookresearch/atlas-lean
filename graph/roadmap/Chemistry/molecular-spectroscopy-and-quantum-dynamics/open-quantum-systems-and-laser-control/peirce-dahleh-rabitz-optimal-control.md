# Peirce-Dahleh-Rabitz Optimal Control Existence Theorem

For a finite-level molecule driven through a dipole coupling, the objective "target expectation minus a fluence penalty" attains its maximum over square-integrable fields, and every optimal field equals an explicit overlap of the forward state with a backward-propagated costate.

Let $N\ge1$, $\hbar>0$, $T>0$ and $\alpha>0$. Let $H_0$, $\mu$ and $O$ be Hermitian $N\times N$ matrices (field-free Hamiltonian, dipole operator, target observable) and $\psi_0\in\mathbb C^N$ a unit vector. For a real field $E\in L^2(0,T)$ let $\psi_E$ be the unique absolutely continuous solution of

$$
i\hbar\,\dot\psi(t)=\big(H_0-\mu E(t)\big)\psi(t),\qquad \psi(0)=\psi_0,
$$

and define

$$
J[E]=\langle\psi_E(T)|O|\psi_E(T)\rangle-\alpha\int_0^TE(t)^2\,dt .
$$

**Theorem.** (i) (Existence.) There is $E^{*}\in L^2(0,T)$ with $J[E^{*}]=\sup_{E\in L^2(0,T)}J[E]$, and every maximizer satisfies $\|E^{*}\|_{L^2}^2\le 2\|O\|/\alpha$. (ii) (First-order condition.) $J$ is Frechet differentiable on $L^2(0,T)$, and if $E^{*}$ is a maximizer, then with $\psi=\psi_{E^{*}}$ and $\lambda$ the solution of $i\hbar\dot\lambda=(H_0-\mu E^{*}(t))\lambda$ on $[0,T]$ with terminal condition $\lambda(T)=O\psi(T)$,

$$
E^{*}(t)=-\frac{1}{\alpha\hbar}\operatorname{Im}\langle\lambda(t)|\mu|\psi(t)\rangle\quad\text{for almost every }t\in[0,T].
$$

In particular every optimal field agrees almost everywhere with a continuous function on $[0,T]$.

## Context

This theorem is the mathematical basis of optimal control of chemical reactions and molecular excitation with shaped laser pulses: it guarantees that optimal fields exist under a fluence penalty and gives the forward-backward equations solved by iterative control algorithms.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $J[E]\le\|O\|-\alpha\|E\|^2$ and $J[0]\ge-\|O\|$, maximizing sequences are bounded in $L^2$ and have weakly convergent subsequences. In finite dimensions the map $E\mapsto\psi_E(T)$ is continuous from the weak topology on bounded subsets of $L^2$ to the norm topology, via the Dyson series in the interaction picture, whose terms are iterated integrals of $E$ against continuous matrix-valued functions; together with weak upper semicontinuity of $-\alpha\|E\|^2$ this gives existence. For (ii), the variation of the solution is $\delta\psi(T)=\frac{i}{\hbar}\int_0^TU(T,t)\mu\psi(t)\,\delta E(t)\,dt$, so the derivative of $J$ is the function $-\frac{2}{\hbar}\operatorname{Im}\langle\lambda(t)|\mu|\psi(t)\rangle-2\alpha E(t)$, with $\lambda(t)=U(t,T)O\psi(T)$; setting it to zero gives the stated equation, and the right-hand side is continuous. Prerequisites are Caratheodory existence and uniqueness for linear ODEs with $L^2$ coefficients, weak compactness in Hilbert spaces, Dyson-series continuity estimates, and Frechet calculus for the control-to-state map.

## Sources

- [A. P. Peirce, M. A. Dahleh, H. Rabitz, Optimal control of quantum-mechanical systems: Existence, numerical approximation, and applications, Phys. Rev. A 37, 4950-4964 (1988)](https://doi.org/10.1103/PhysRevA.37.4950)
