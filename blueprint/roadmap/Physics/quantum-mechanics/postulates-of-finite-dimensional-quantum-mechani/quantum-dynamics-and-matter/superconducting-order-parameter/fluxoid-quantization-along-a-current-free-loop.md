# Fluxoid quantization along a current-free loop

If a nowhere-vanishing wave function carries zero probability current at every point of a closed loop, the circulation of the vector potential around the loop is an integer multiple of $2\pi\hbar/q$, the integer being the winding number of the wave function along the loop.

**Theorem.** Let $d\ge2$, $U\subseteq\mathbb R^d$ open, $m,\hbar>0$ and $q\ne0$. Let $\psi:U\to\mathbb C\setminus\{0\}$ be continuously differentiable and $A:U\to\mathbb R^d$ continuous, and let

$$
J=\frac\hbar m\operatorname{Im}\big(\overline\psi\,\nabla\psi\big)-\frac qm\,A\,|\psi|^2
$$

be the static probability current. Let $\gamma:[0,1]\to U$ be a piecewise continuously differentiable closed curve with $J(\gamma(s))=0$ for all $s$. Then

$$
\oint_\gamma A\cdot d\ell=\frac{2\pi\hbar}q\,w,
$$

where $w\in\mathbb Z$ is the winding number about $0$ of the closed curve $\psi\circ\gamma$ in $\mathbb C\setminus\{0\}$. If moreover $d=3$ and $A$ extends to a continuously differentiable field on an open set containing a compact oriented piecewise smooth surface $\Sigma$ whose boundary is a single closed curve that $\gamma$ traverses once, in the orientation induced by $\Sigma$ (where $\Sigma$ need not lie in $U$), then the flux of $B=\nabla\times A$ through $\Sigma$ is $\frac{2\pi\hbar}q\,w$.

In the macroscopic-wave-function description of a superconductor that Feynman uses, $\psi$ is the order parameter, $q$ the charge of the carriers it describes, and the current vanishes in the interior of a thick superconducting ring away from its surface; the theorem then says the magnetic flux through the ring is an integer multiple of $2\pi\hbar/|q|$. That the current vanishes inside, and the value of $q$, are physical inputs: the measured flux quantum corresponds to $|q|=2e$, which Feynman attributes to the pairing of electrons. For a loop that can be shrunk to a point inside $U$ the winding number is $0$, so a nonzero flux needs a hole in the region where $\psi\ne0$.

## Expansion

Since $\psi\ne0$, $J=0$ on $\gamma$ means $A(\gamma(s))=\frac\hbar q\operatorname{Im}\big(\nabla\psi/\psi\big)(\gamma(s))$. Hence

$$
\oint_\gamma A\cdot d\ell=\frac\hbar q\operatorname{Im}\int_0^1\frac{(\psi\circ\gamma)'(s)}{(\psi\circ\gamma)(s)}\,ds=\frac\hbar q\cdot2\pi w,
$$

because for a piecewise continuously differentiable closed curve $c$ in $\mathbb C\setminus\{0\}$ the integral $\int_0^1c'/c\,ds$ equals $\log c(1)-\log c(0)$ along a continuous branch, whose real part vanishes and whose imaginary part is $2\pi$ times the winding number. The flux statement is Stokes's theorem for $\Sigma$.

Statement prerequisites:

- [Probability current and continuity equation in an electromagnetic field](../schrodinger-wave-mechanics/probability-current-in-an-electromagnetic-field.md)

Proof prerequisites:

- [Probability current and continuity equation in an electromagnetic field](../schrodinger-wave-mechanics/probability-current-in-an-electromagnetic-field.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 21-5 and 21-7 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S7)); the source writes the current of the superconducting wave function in terms of its phase, sets it to zero inside a ring, and obtains the quantization of the trapped flux.
