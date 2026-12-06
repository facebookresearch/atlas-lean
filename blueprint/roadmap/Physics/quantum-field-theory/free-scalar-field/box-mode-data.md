# Periodic box data for a massive scalar mode

Fix the spatial modes before introducing the quantum states. The box sets the spacing of the momenta; it does not itself discard high momenta.

**Definition.** In units $\hbar=c=1$, the data are $L,m\in\mathbb R$ with $L>0$, $m>0$, and a nonempty finite set of integer triples $J\subset\mathbb Z^3$ with $-J=J$. Let $T_L^3=\mathbb R^3/(L\mathbb Z)^3$, with the volume measure of the fundamental cube $[0,L)^3$, of total mass $V=L^3$. Its retained momenta are $K=\{2\pi j/L:j\in J\}$. For $k\in K$, $x\in T_L^3$, $t\in\mathbb R$, the spatial wave, frequency and positive-frequency mode are

$$
b_k(x)=V^{-1/2}e^{ik\cdot x},\qquad \omega_k=\sqrt{m^2+|k|^2},\qquad u_k(t,x)=\frac{b_k(x)e^{-i\omega_k t}}{\sqrt{2\omega_k}}.
$$

## Why use integer labels?

Replacing a representative $x$ by $x+Lh$ with $h\in\mathbb Z^3$ changes the phase by an integer multiple of $2\pi$. The map $j\mapsto 2\pi j/L$ is injective, so an occupation indexed by $J$ is the same data as one indexed by $K$. A zero mode is allowed but not required. If present it has $\omega_0=m>0$. Opposite momenta have equal frequencies, not identical labels unless $k=0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Tong, *Quantum Field Theory*, [§2.1, Eqs. (2.79)–(2.82)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1) and [§2.3, periodic volume before Eq. (2.100)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS3).
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (2)–(4)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for the finite-volume normalization. Here only the specified finite set of Fourier labels is used.
