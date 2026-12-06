# Spectral gap of the adiabatic Grover Hamiltonian

The adiabatic search Hamiltonian $H(s) = (1-s)(I - |u\rangle\langle u|) + s(I - |m\rangle\langle m|)$ on $\mathbb{C}^N$ has spectral gap $\Delta(s) = \sqrt{1 - 4(1 - 1/N)s(1-s)}$, with minimum $1/\sqrt{N}$ at $s = 1/2$.

Let $n \ge 1$ and $N = 2^n$, let $|m\rangle \in \mathbb{C}^N$ be a marked basis state, let $|u\rangle = \frac{1}{\sqrt{N}}\sum_{x=0}^{N-1} |x\rangle$ be the uniform superposition, and consider the adiabatic search Hamiltonian on $[0, 1]$:

$$
H(s) = (1 - s)\bigl(I - |u\rangle\langle u|\bigr) + s\bigl(I - |m\rangle\langle m|\bigr).
$$

On the invariant subspace $\operatorname{span}\{|m\rangle, |m^\perp\rangle\}$ (where $|m^\perp\rangle = \frac{1}{\sqrt{N-1}}\sum_{x \neq m} |x\rangle$), the two lowest eigenvalues of $H(s)$ are $\frac{1}{2}(1 \mp \Delta(s))$ with exact gap

$$
\Delta(s) = \sqrt{1 - 4\left(1 - \frac{1}{N}\right) s(1 - s)}, \qquad \Delta_{\min} = \Delta(1/2) = \frac{1}{\sqrt{N}}.
$$

## Proof sketch

Restricting $H(s)$ to $\operatorname{span}\{|m\rangle, |m^\perp\rangle\}$ gives a $2 \times 2$ Hermitian matrix of trace $1$ and determinant $s(1 - s)(1 - 1/N)$, yielding eigenvalues $\frac{1 \pm \Delta(s)}{2}$ with $\Delta(s) = \sqrt{1 - 4(1-1/N)s(1-s)}$.

## Depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Proof depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)

## Sources

- J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65 (2002), 042308, Section III. <https://doi.org/10.1103/PhysRevA.65.042308>
