# Creating a quantum raises the normal-ordered field energy

A creator changes exactly one entry of an occupation vector. Its normalization changes the length of a ket but not the size of the energy increment.

**Theorem.** Let $K$ be the [retained box momenta](box-mode-data.md), with $m,L>0$ and frequencies $\omega_k$, and use the [occupation operators](occupation-domain-ladders.md) on $\mathcal D_K$. Define $H_0=\sum_{k\in K}\omega_kN_k$ and $E(n)=\sum_{k\in K}\omega_kn_k$. For every $q\in K$,

$$
[H_0,a_q^\dagger]=\omega_q a_q^\dagger\quad\text{on }\mathcal D_K.
$$

Consequently if $0\ne v\in\mathcal D_K$ and $H_0v=Ev$, then $a_q^\dagger v$ is a nonzero eigenvector of $H_0$ with eigenvalue $E+\omega_q$.

## Proof

The lowering and raising rules give $N_k|n\rangle=n_k|n\rangle$, including $n_k=0$. Thus $H_0|n\rangle=E(n)|n\rangle$. On this ket, the commutator is $\sqrt{n_q+1}(E(n+e_q)-E(n))|n+e_q\rangle$, and the difference in parentheses is $\omega_q$. Finite linearity proves the identity on the domain. Creation is injective there: $n\mapsto n+e_q$ is injective and every creation weight is positive. This proves nonvanishing even on superpositions. The step is an occupation-space statement; the [field energy integral](energy-of-field-quanta.md) explains why this weighted number operator is the vacuum-subtracted field Hamiltonian.

## Depends on

- [Periodic box data](box-mode-data.md)
- [Occupation kets and ladder maps](occupation-domain-ladders.md)

## Proof depends on

- [Periodic box data](box-mode-data.md)
- [Occupation kets and ladder maps](occupation-domain-ladders.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.1.1, Eqs. (2.87)–(2.92)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1) and [§2.4, Eqs. (2.116)–(2.118)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4).
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (4) and (7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for $N_k$ and the weights in the finite-volume model.
