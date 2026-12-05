# A free real scalar field with a finite mode cutoff

The box selects the allowed momenta. A separate choice selects which momenta to keep. Each retained momentum labels a bosonic oscillator; cutting off this list does not put a ceiling on any oscillator’s occupation.

**Definition.** Work in units $\hbar=c=1$. Take a cube of side $L>0$ with opposite faces identified, volume $V=L^3$, mass $m>0$, and a nonempty finite set $K=-K\subset (2\pi/L)\mathbb Z^3$. For $k\in K$ set $\omega_k=\sqrt{m^2+|k|^2}$ and $u_k(t,x)=e^{i(k\cdot x-\omega_k t)}/\sqrt{2V\omega_k}$. On $\ell^2(\mathbb N_0^K)$ use the orthonormal occupation kets $|n\rangle$, $n=(n_k)_{k\in K}$. The working domain $\mathcal D$ is their finite linear span. For $e_k$ the occupation vector with a single unit at $k$, define

$$
a_k^\dagger|n\rangle=\sqrt{n_k+1}\,|n+e_k\rangle,\qquad
a_k|n\rangle=\begin{cases}\sqrt{n_k}\,|n-e_k\rangle & n_k>0,\\0 & n_k=0.\end{cases}
$$

The regulated field and its conjugate momentum are the following operators on $\mathcal D$, for real time $t$ and position $x$ in the box:

$$
\phi_K(t,x)=\sum_{k\in K}\big(u_k(t,x)a_k+\overline{u_k(t,x)}a_k^\dagger\big),\qquad
\pi_K(t,x)=\partial_t\phi_K(t,x)=-i\sum_{k\in K}\omega_k\big(u_k(t,x)a_k-\overline{u_k(t,x)}a_k^\dagger\big).
$$

## From a classical wave to the mode labels

Start with the free equation $\partial_t^2\phi-\Delta\phi+m^2\phi=0$ and $\pi=\partial_t\phi$. In the finite Fourier series $\phi(t,x)=V^{-1/2}\sum_{k\in K}q_k(t)e^{ik\cdot x}$, reality requires $q_{-k}=\overline{q_k}$. Since $-\Delta e^{ik\cdot x}=|k|^2 e^{ik\cdot x}$, orthogonality gives $\ddot q_k+\omega_k^2 q_k=0$. The zero mode, when retained, has frequency $m$, not zero.

For a nonzero pair $k,-k$, the real cosine and sine amplitudes give **two** real oscillator coordinates. In the traveling-wave basis the annihilators $a_k$ and $a_{-k}$ are independent: it is the Fourier coefficient of the **field** at $-k$ that is the adjoint of the coefficient at $k$, not $a_{-k}=a_k^\dagger$. A zero mode contributes just one real coordinate.

## Why this domain matters

Every finite product of the displayed operators sends $\mathcal D$ into itself. With $[A,B]=AB-BA$, different modes act independently. For one mode, $a_ka_k^\dagger$ multiplies $|n\rangle$ by $n_k+1$, while $a_k^\dagger a_k$ multiplies it by $n_k$. Hence $[a_k,a_j^\dagger]=\delta_{kj}I$ on $\mathcal D$; two creators or two annihilators commute. The unit vacuum is the all-zero ket, annihilated by every $a_k$. There is no largest $n_k$. The daggers express the inner-product adjoint relation on the common domain, not a claim that these operators are bounded on the full Hilbert space.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Tong, *Quantum Field Theory*, [§2.1, Eqs. (2.79)–(2.86)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1) (mode equation and ladder operators), [§2.2, Eqs. (2.93)–(2.95)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS2) (field, momentum and commutators), and [§2.4, Eqs. (2.123)–(2.126)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx1) (bosonic occupation sectors).
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (2)–(7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for the box normalization, Kronecker commutator and oscillator Hamiltonian. Here the Fourier sum is restricted to $K$; neither the full periodic sum nor its infinite-volume limit is required.
