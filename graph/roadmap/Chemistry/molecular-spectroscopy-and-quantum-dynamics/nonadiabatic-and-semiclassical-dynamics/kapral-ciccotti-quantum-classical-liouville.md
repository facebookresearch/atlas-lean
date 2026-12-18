# Kapral-Ciccotti Quantum-Classical Liouville Equation

Partially Wigner-transforming the heavy bath and truncating the Moyal expansion at first order in the square root of the mass ratio gives the quantum-classical Liouville equation, which conserves energy and is exact when the bath is harmonic and bilinearly coupled.

**Setting.** Let $\mathcal{H}_s$ be the Hilbert space of a light quantum subsystem and let the bath have position and momentum $X=(R,P)\in\mathbb{R}^{2N}$ with mass $M$. The partial Wigner transform over the bath assigns to an operator $\hat A$ on $\mathcal{H}_s\otimes L^2(\mathbb{R}^N)$ an operator-valued function $A_W(X)$ on $\mathcal{H}_s$. Let $\Lambda=\overleftarrow{\nabla}_R\cdot\overrightarrow{\nabla}_P-\overleftarrow{\nabla}_P\cdot\overrightarrow{\nabla}_R$ and, for operator-valued $A_W,B_W$, let $\{A_W,B_W\}=A_W\Lambda B_W=\nabla_RA_W\cdot\nabla_PB_W-\nabla_PA_W\cdot\nabla_RB_W$ keep the operator order (so $\{A_W,B_W\}\ne-\{B_W,A_W\}$ in general). The exact Heisenberg evolution of an observable reads

$$
\partial_tA_W=\frac{i}{\hbar}\Bigl(H_We^{i\hbar\Lambda/2}A_W-A_We^{i\hbar\Lambda/2}H_W\Bigr).
$$

**Statement.** (i) After scaling the bath variables by the thermal or characteristic units of the light and heavy masses $m\ll M$, the operator $\hbar\Lambda$ is of order $\mu=\sqrt{m/M}$, and truncating the exact evolution at first order in $\mu$ yields the quantum-classical Liouville equation

$$
\partial_tA_W=\frac{i}{\hbar}[H_W,A_W]-\frac12\bigl(\{H_W,A_W\}-\{A_W,H_W\}\bigr),
$$

with the corresponding density equation $\partial_t\rho_W=-\frac{i}{\hbar}[H_W,\rho_W]+\frac12(\{H_W,\rho_W\}-\{\rho_W,H_W\})$. (ii) The quantum-classical bracket of $H_W$ with itself vanishes, so $H_W$ is a constant of motion and the total energy $\mathrm{Tr}_s\int H_W\rho_W(t)\,dX$ is conserved. (iii) If $H_W(R,P)=\frac{|P|^2}{2M}+\frac12R^{T}KR+\hat h_s+R\cdot\hat c$ with a constant symmetric matrix $K$, a self-adjoint subsystem Hamiltonian $\hat h_s$ and a vector $\hat c$ of self-adjoint subsystem operators (harmonic bath, bilinear coupling), then all terms of order $\Lambda^n$ with $n\ge2$ in the exact evolution cancel, and the quantum-classical Liouville equation is exact. (iv) In the adiabatic basis $|\alpha;R\rangle$ of $\hat h_s+R\cdot\hat c+\frac12R^{T}KR$, or more generally of the bath-position-dependent electronic Hamiltonian, the evolution operator splits into adiabatic classical Liouville operators on each surface or surface pair plus a coupling operator that involves only the nonadiabatic coupling vectors $d_{\alpha\beta}(R)=\langle\alpha;R|\nabla_R|\beta;R\rangle$ contracted with $P/M$, combined with momentum-derivative operators that produce momentum shifts at nonadiabatic transitions.

## Context

The quantum-classical Liouville equation provides a systematic derivation of mixed quantum-classical dynamics for electronic or proton degrees of freedom coupled to nuclear or solvent baths, and its adiabatic-basis form gives a first-principles basis for surface-hopping schemes with momentum adjustment; its bracket fails the Jacobi identity in general.

## Depends on

- [Groenewold-Moyal Phase-Space Evolution Theorem](moyal-wigner-phase-space-evolution.md)

## Proof depends on

- [Groenewold-Moyal Phase-Space Evolution Theorem](moyal-wigner-phase-space-evolution.md)

## Expansion

The exact evolution follows from the Groenewold product rule applied only to the bath variables, with the subsystem operators kept as noncommuting coefficients. Expanding $e^{i\hbar\Lambda/2}$ to first order gives the commutator term and the antisymmetrized ordered Poisson brackets, and energy conservation follows by substituting $A_W=H_W$. For the harmonic bilinear Hamiltonian, the second bath derivatives of $H_W$ are scalar multiples of the identity and its third derivatives vanish, so the order-two terms cancel between the two orderings and higher terms vanish identically. The adiabatic-basis form follows by expressing $\nabla_R$ acting on basis-dependent matrix elements through the coupling vectors. Prerequisites include the partial Wigner transform for operator-valued symbols, the operator-ordered Moyal expansion with remainder, and the adiabatic basis with smooth dependence on bath coordinates away from degeneracies.

## Sources

- [R. Kapral, G. Ciccotti, Mixed quantum-classical dynamics, J. Chem. Phys. 110, 8919-8929 (1999)](https://doi.org/10.1063/1.478811)
