# Møller wave operators and the intertwining property

The Møller wave operators $W_\pm(H, H_0)$ take the strong limits of $e^{itH}e^{-itH_0}$ on $\mathcal{H}_{\mathrm{ac}}(H_0)$ as $t \to \pm\infty$, identifying interacting scattering states with asymptotic free evolutions and intertwine $H$ with $H_0$.

Let $H_0$ and $H$ be self-adjoint operators on a complex Hilbert space $\mathcal{H}$, and let $P_{\mathrm{ac}}(H_0)$ denote the orthogonal projection onto the absolutely continuous subspace $\mathcal{H}_{\mathrm{ac}}(H_0)$ of $H_0$ (vectors whose spectral measure is absolutely continuous with respect to Lebesgue measure on $\mathbb{R}$).

The **Møller wave operators** $W_\pm(H, H_0)$ exist if the strong limits

$$
W_\pm(H, H_0)\phi = \lim_{t \to \pm\infty} e^{itH} e^{-itH_0} P_{\mathrm{ac}}(H_0)\phi
$$

exist in $\mathcal{H}$ for every $\phi \in \mathcal{H}$. (In the convention of Reed–Simon, $\Omega_\pm(H, H_0) = W_\mp(H, H_0)$, so $\Omega_+$ corresponds to $t \to -\infty$ incoming states and $\Omega_-$ to $t \to +\infty$ outgoing states; both conventions yield identical structural properties.)

Whenever $W_\pm(H, H_0)$ exist:

1. **Partial isometry:** $W_\pm(H, H_0)$ is a partial isometry with initial space $\mathcal{H}_{\mathrm{ac}}(H_0)$ ($W_\pm^* W_\pm = P_{\mathrm{ac}}(H_0)$) and closed final space $\operatorname{ran} W_\pm \subseteq \mathcal{H}_{\mathrm{ac}}(H)$.
2. **Intertwining:** For every $s \in \mathbb{R}$, $e^{isH} W_\pm = W_\pm e^{isH_0}$, and consequently $W_\pm D(H_0) \subseteq D(H)$ with $H W_\pm \phi = W_\pm H_0 \phi$ for all $\phi \in D(H_0)$, and $f(H) W_\pm = W_\pm f(H_0)$ for every bounded Borel function $f : \mathbb{R} \to \mathbb{C}$.
3. **Chain rule:** If $W_\pm(H_1, H_0)$ and $W_\pm(H_2, H_1)$ exist, then $W_\pm(H_2, H_0)$ exists and equals $W_\pm(H_2, H_1) W_\pm(H_1, H_0)$.

## Depends on

- [Stone's theorem on one-parameter unitary groups](../unbounded-spectral-theory-and-hamiltonians/stone-theorem-unitary-groups.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Stone's theorem on one-parameter unitary groups](../unbounded-spectral-theory-and-hamiltonians/stone-theorem-unitary-groups.md)

## Sources

- D. R. Yafaev, *Mathematical Scattering Theory: General Theory*, Translations of Mathematical Monographs 105, AMS, 1992. https://doi.org/10.1090/mmono/105.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics III: Scattering Theory*, Academic Press, 1979 (ISBN 978-0-12-585003-2).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 12, §12.1, Lemma 12.1 and Theorem 12.2, in Teschl's convention, with $D(\Omega_\pm)$ in place of $\mathcal{H}_{\mathrm{ac}}(H_0)$.
