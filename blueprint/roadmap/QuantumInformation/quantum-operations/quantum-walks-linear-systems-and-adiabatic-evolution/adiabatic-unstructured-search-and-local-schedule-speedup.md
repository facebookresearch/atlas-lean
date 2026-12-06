# Adiabatic unstructured search and local schedule quadratic speedup

For the adiabatic Grover Hamiltonian $H(s) = (1-s)(I - |u\rangle\langle u|) + s(I - |m\rangle\langle m|)$ on $\mathbb{C}^N$ ($N \ge 2$), the spectral gap $\Delta(s) = \sqrt{1 - 4(1-1/N)s(1-s)}$ reaches $1/\sqrt{N}$; a linear schedule suffices at $T = O(N/\varepsilon)$, while $\dot{s} \propto \Delta(s)^p$ ($1 < p < 2$) rigorously achieves $T = O(\sqrt{N}/\varepsilon)$.

Let $N \ge 2$, let $|m\rangle \in \mathbb{C}^N$ be a marked basis state, let $|u\rangle = \frac{1}{\sqrt{N}}\sum_{x=0}^{N-1} |x\rangle$ be the uniform superposition, and consider the adiabatic search Hamiltonian on $[0, 1]$:

$$
H(s) = (1 - s)\bigl(I - |u\rangle\langle u|\bigr) + s\bigl(I - |m\rangle\langle m|\bigr).
$$

**(1) Exact two-dimensional reduction and spectral gap.** On the invariant subspace $\operatorname{span}\{|m\rangle, |m^\perp\rangle\}$ (where $|m^\perp\rangle = \frac{1}{\sqrt{N-1}}\sum_{x \neq m} |x\rangle$), the two lowest eigenvalues of $H(s)$ are $\frac{1}{2}(1 \mp \Delta(s))$ with exact gap

$$
\Delta(s) = \sqrt{1 - 4\left(1 - \frac{1}{N}\right) s(1 - s)}, \qquad \Delta_{\min} = \Delta(1/2) = \frac{1}{\sqrt{N}}.
$$

**(2) Linear schedule versus local-gap schedule.** (Roland–Cerf 2002; Jansen–Ruskai–Seiler 2007, Section VI)
- For the linear schedule $s(t) = t/T$, $\int_0^1 \Delta(s)^{-3}\,ds = N$, so the rigorous adiabatic theorem guarantees error $\le \varepsilon$ with $T = O(N / \varepsilon)$ (no quadratic speedup).
- Under the Roland–Cerf local-adiabatic heuristic $\frac{ds}{dt} = \varepsilon\,\Delta(s)^2$, the exact integral

$$
T = \frac{1}{\varepsilon} \int_0^1 \frac{ds}{\Delta(s)^2} = \frac{\sqrt{N}}{\varepsilon \sqrt{1 - 1/N}}\, \arctan\bigl(\sqrt{N - 1}\bigr) \le \frac{\pi \sqrt{N}}{2 \varepsilon}
$$

achieves $O(\sqrt{N}/\varepsilon)$ runtime (for $p = 2$, the rigorous Jansen–Ruskai–Seiler bound yields error $O(\varepsilon \log N)$ because $\int_0^1 \Delta(s)^{-1}\,ds = \Theta(\log N)$). Choosing any power-law schedule $\dot{s}(t) = c_p\,\Delta(s)^p$ with $1 < p < 2$ (such as $p = 3/2$) makes $\int_0^1 \Delta(s)^{p - 3}\,ds = O(N^{1 - p/2})$ and yields rigorous adiabatic error $\le \varepsilon$ in evolution time $T = O(\sqrt{N}/\varepsilon)$ (Jansen–Ruskai–Seiler 2007, Section VI), matching Grover's optimal $\Theta(\sqrt{N})$ scaling.

## Proof sketch

Restricting $H(s)$ to $\operatorname{span}\{|m\rangle, |m^\perp\rangle\}$ gives a $2 \times 2$ Hermitian matrix of trace $1$ and determinant $s(1 - s)(1 - 1/N)$, yielding eigenvalues $\frac{1 \pm \Delta(s)}{2}$ with $\Delta(s) = \sqrt{1 - 4(1-1/N)s(1-s)}$. Substituting $u = 2s - 1 \in [-1, 1]$ gives $\Delta(s)^2 = \frac{1}{N} + (1 - \frac{1}{N}) u^2$, whence elementary integration evaluates $\int_0^1 \Delta(s)^{-2}\,ds = \frac{\sqrt{N}}{\sqrt{1-1/N}}\arctan(\sqrt{N-1}) \le \frac{\pi}{2}\sqrt{N}$ and $\int_0^1 \Delta(s)^{-3}\,ds = N$. Reparameterizing $\tilde{H}(\tau) = H(f(\tau))$ with $f'(\tau) = c_p\,\Delta(f(\tau))^p$ ($1 < p < 2$) and substituting $\dot{\tilde{H}} = f' H'$, $\ddot{\tilde{H}} = f'' H'$ into Jansen–Ruskai–Seiler Theorem 3 bounds both $\|\ddot{\tilde{H}}\|/\Delta^2$ and $\|\dot{\tilde{H}}\|^2/\Delta^3$ integrals by $O(\sqrt{N}/T)$, proving error $\le \varepsilon$ at $T = O(\sqrt{N}/\varepsilon)$.

## Depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Proof depends on

- [Rigorous quantum adiabatic theorem and inverse-gap-squared scaling](rigorous-quantum-adiabatic-theorem-and-gap-scaling.md)

## Sources

- J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65 (2002), 042308, Section III. <https://doi.org/10.1103/PhysRevA.65.042308>
- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Section VI (arXiv:quant-ph/0603175v3). <https://doi.org/10.1063/1.2798382>
