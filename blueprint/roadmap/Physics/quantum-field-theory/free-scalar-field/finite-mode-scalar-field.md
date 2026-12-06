# A free real scalar field with a finite mode cutoff

The box selects the allowed momenta. A separate choice selects which momenta to keep. Each retained momentum labels a bosonic oscillator; cutting off this list does not put a ceiling on any oscillator’s occupation.

**Definition.** Use the [periodic box data](box-mode-data.md) with $L,m>0$, finite nonempty $K=-K$, frequencies $\omega_k$, and waves $u_k(t,x)$. Use the [occupation domain and its ladder maps](occupation-domain-ladders.md) for these labels. Thus the same $k$ indexes a spatial wave and a shift of the occupation vector. No mode has an occupation ceiling.

The regulated field and its conjugate momentum are the following operators on $\mathcal D$, for real time $t$ and position $x$ in the box:

$$
\phi_K(t,x)=\sum_{k\in K}\big(u_k(t,x)a_k+\overline{u_k(t,x)}a_k^\dagger\big),\qquad
\pi_K(t,x)=\partial_t\phi_K(t,x)=-i\sum_{k\in K}\omega_k\big(u_k(t,x)a_k-\overline{u_k(t,x)}a_k^\dagger\big).
$$

## From a classical wave to the field operators

The [classical mode equation](classical-box-mode-equation.md) explains the time phase of $u_k$. For a nonzero pair $k,-k$, the cosine and sine amplitudes give two real classical oscillator coordinates. In the quantum field it is the spatial Fourier coefficient at $-k$ that is the adjoint of the coefficient at $k$, not $a_{-k}=a_k^\dagger$. A zero mode contributes one real coordinate.

The derivative in the formula is taken on each input ket: only the scalar coefficients depend on $t$. Both operators act on the finite span, not on all of its Hilbert completion. The [ladder relations](occupation-ladder-relations.md) can now be used to compute their equal-time commutators.

## Depends on

- [Periodic box data for a massive scalar mode](box-mode-data.md)
- [Occupation kets and ladder maps on the finite-particle domain](occupation-domain-ladders.md)

## Proof depends on

- [Periodic box data for a massive scalar mode](box-mode-data.md)
- [Occupation kets and ladder maps on the finite-particle domain](occupation-domain-ladders.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.1, Eqs. (2.79)–(2.86)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1) (mode equation and ladder operators), [§2.2, Eqs. (2.93)–(2.95)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2) (field, momentum and commutators), and [§2.4, Eqs. (2.123)–(2.126)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx1) (bosonic occupation sectors).
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (2)–(7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for the box normalization, Kronecker commutator and oscillator Hamiltonian. Here the Fourier sum is restricted to $K$; neither the full periodic sum nor its infinite-volume limit is required.
