# Critical domain size and unstable Neumann mode count

On a one-dimensional domain $[0, L]$ with homogeneous Neumann boundary conditions and an open Turing instability band $(k_-^2, k_+^2)$ ($0 < k_- < k_+$), no non-constant Neumann mode is linearly unstable when $L \le \pi / k_+$, at least one unstable mode exists whenever $L > \pi / (k_+ - k_-)$, and the count grows as $(k_+ - k_-) L / \pi$.

**Setting.** Consider a two-component reaction–diffusion system on $[0, L]$ ($L > 0$) with homogeneous Neumann boundary conditions whose linearized spatial eigenvalues are $k_n^2 = (n \pi / L)^2$ ($n \in \mathbb{N}_{\ge 1}$) and whose continuous Turing instability band is the open interval $(k_-^2, k_+^2)$ with $0 < k_- < k_+$. Let

$$N(L) = \bigl|\{n \in \mathbb{N}_{\ge 1} : k_-^2 < (n \pi / L)^2 < k_+^2\}\bigr|$$

be the count of unstable non-constant Neumann modes.

**Theorem (Murray 1D critical domain size and mode count).**

1. **Minimum domain length:** For every $L \in (0, \pi / k_+]$, $N(L) = 0$ (no non-constant Neumann mode fits inside the instability band).
2. **Exact mode-count bounds:** Since $k_- < n\pi/L < k_+ \iff \frac{k_- L}{\pi} < n < \frac{k_+ L}{\pi}$, the number of unstable modes satisfies

$$\frac{k_+ - k_-}{\pi}\, L - 1 \le N(L) \le \frac{k_+ - k_-}{\pi}\, L + 1$$

for every $L > 0$.

3. **Guaranteed patterning and asymptotic growth:** Whenever $L > \frac{\pi}{k_+ - k_-}$, the open interval $(k_- L / \pi, k_+ L / \pi)$ has length strictly exceeding $1$, so $N(L) \ge 1$ unconditionally; moreover $\lim_{L \to \infty} N(L) / L = (k_+ - k_-) / \pi$.

## Expansion

Statement prerequisites:

- [Turing instability](../../turing-patterns-and-diffusion-driven-instability/turing-instability.md)
- [Existence of an unstable Neumann wavenumber](../../turing-patterns-and-diffusion-driven-instability/exists-is-unstable-mode-neumann-wavenumb.md)

Proof prerequisites:

- [Existence of an unstable Neumann wavenumber](../../turing-patterns-and-diffusion-driven-instability/exists-is-unstable-mode-neumann-wavenumb.md)

## Sources

- J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical Applications*, 3rd ed., Springer (2003), Ch. 2, §§2.4–2.5. <https://doi.org/10.1007/b98869>
