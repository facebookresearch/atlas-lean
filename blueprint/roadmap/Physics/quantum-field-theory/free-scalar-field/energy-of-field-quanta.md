# Energy accounting for a free scalar field in a box

The spatial integral of the field energy counts one oscillator for each retained momentum. Subtracting the vacuum energy leaves an energy counter: it reads zero on the vacuum and increases by exactly the frequency of the mode in which a quantum is created.

**Theorem.** Use the [finite-mode real scalar field](finite-mode-scalar-field.md) in units $\hbar=c=1$, with $m>0$, periodic volume $V=L^3$, $L>0$, and $K=-K$ finite and nonempty. On the finite-particle domain $\mathcal D$, put $N_k=a_k^\dagger a_k$. Interpret the spatial integral on an input ket coefficientwise: every product is a finite sum of ladder words with smooth scalar coefficients. For every real $t$, the quadratic free-field Hamiltonian on that domain is

$$
H_{\rm bare}=\tfrac12\int_V\left(\pi_K^2+\sum_{j=1}^3(\partial_j\phi_K)^2+m^2\phi_K^2\right)d^3x
=\sum_{k\in K}\omega_k\big(N_k+\tfrac12 I\big).
$$

Normal ordering with respect to the oscillator vacuum gives $H=\sum_{k\in K}\omega_k N_k$. In particular, $H_{\rm bare}-H=E_{\rm vac} I$ with $E_{\rm vac}=\tfrac12\sum_{k\in K}\omega_k$. The scalar is independent of the state.

## Derivation

Insert the finite wave sums in the integral. The box integral of $e^{i(k-p)\cdot x}$ gives $V\delta_{kp}$. A term with two annihilators survives the spatial integral only for $p=-k$; its coefficient is proportional to $-\omega_k^2+|k|^2+m^2=0$. The two-creator terms cancel for the same reason. The mixed terms leave $\tfrac12\sum_k\omega_k(a_ka_k^\dagger+a_k^\dagger a_k)$. Writing $a_ka_k^\dagger=N_k+I$ gives the bare Hamiltonian. **Normal ordering** instead puts creators to the left without keeping that commutator term: it drops half a quantum of energy *per mode*, times the identity. It drops no particle states, frequency differences, or terms depending on occupation.

## Application: one and two quanta

Apply the [creation energy step](creation-energy-step.md) to the vacuum and then again to a one-quantum ket. The unit ket $a_q^\dagger|0\rangle$ has energy $\omega_q$. For distinct $p,q$ the ket $a_p^\dagger a_q^\dagger|0\rangle$ is already normalized and has energy $\omega_p+\omega_q$. For $p=q$ the unit ket is $(a_q^\dagger)^2|0\rangle/\sqrt{2}$, of energy $2\omega_q$. All three energies are relative to the vacuum.

## Worked capstone: three modes, two distinct energy increments

Take $L=2\pi$, $m=3$, and $K=\{0,+q,-q\}$ with $q=(4,0,0)$. The frequencies are $3,5,5$. The bare vacuum energy is $(3+5+5)/2=13/2$; its normal-ordered energy is zero.

1. Create a rest quantum: $a_0^\dagger|0\rangle$ has energy $3$.
2. Create a $+q$ quantum in that state: the new ket has energy $3+5=8$, or $29/2$ before normal ordering.
3. Start again, now with one $+q$ quantum of energy $5$. After creating a second $+q$ quantum, divide the resulting ket by $\sqrt{2}$ to obtain the unit ket of energy $10$. A $-q$ instead gives a different, already normalized ket of the same energy $10$. The first has occupation two in one mode; the second has one in each of two modes. Energy alone cannot distinguish them.

## What goes wrong with an occupation cutoff?

If a single oscillator is replaced by the span of $|0\rangle,\ldots,|M\rangle$ and both ladder operators are compressed to that space, the compressed creator kills $|M\rangle$. The commutator on that top ket is $-M|M\rangle$, not $|M\rangle$: its two terms are $0$ and $M|M\rangle$. This is why restricting *momenta* preserves the exact ladder commutators of the retained modes, while the field commutator contains their Fourier projection. Restricting *occupations* instead breaks even the single-mode ladder commutator. No part of this calculation removes the momentum cutoff, sends the box volume to infinity, or constructs an interacting field.

## Depends on

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)
- [Occupation kets and ladder maps on the finite-particle domain](occupation-domain-ladders.md)

## Proof depends on

- [A free real scalar field with a finite mode cutoff](finite-mode-scalar-field.md)
- [The occupation shifts realize the bosonic ladder relations](occupation-ladder-relations.md)
- [Periodic box data for a massive scalar mode](box-mode-data.md)
- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

## Sources

- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (3)–(7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf): the field expansion, box integral, cancellation and half quantum per mode.
- David Tong, *Quantum Field Theory*, [§2.2, “The Hamiltonian,” derivation ending in Eq. (2.97)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2.SSSx1) (quadratic field energy), [§2.3, Eqs. (2.98)–(2.104)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS3) (vacuum and normal ordering) and [§2.4, Eqs. (2.116)–(2.126)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4) (creation raises energy and builds symmetric multiparticle states). The three-mode and compressed-oscillator calculations specialize the ladder rules; they are not limiting arguments.
