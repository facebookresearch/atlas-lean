# Asymptotic completeness and unitarity of the scattering operator

Wave operators $W_\pm(H, H_0)$ are complete when their ranges fill $\mathcal{H}_{\mathrm{ac}}(H)$, and asymptotically complete when moreover $\mathcal{H}_{\mathrm{sc}}(H) = \{0\}$, making the scattering operator $S = W_+^* W_-$ unitary.

Let $H_0$ and $H$ be self-adjoint operators on a complex Hilbert space $\mathcal{H}$ for which the Møller wave operators $W_\pm(H, H_0)$ exist. Recall the canonical orthogonal spectral decomposition

$$
\mathcal{H} = \mathcal{H}_{\mathrm{pp}}(H) \oplus \mathcal{H}_{\mathrm{ac}}(H) \oplus \mathcal{H}_{\mathrm{sc}}(H)
$$

into pure-point, absolutely continuous, and singular continuous subspaces.

1. **Completeness:** The wave operators $W_\pm(H, H_0)$ are **complete** if

$$
\operatorname{ran} W_+(H, H_0) = \operatorname{ran} W_-(H, H_0) = \mathcal{H}_{\mathrm{ac}}(H).
$$

Equivalently, the inverse wave operators $W_\pm(H_0, H)$ exist, in which case $W_\pm(H_0, H) = W_\pm(H, H_0)^*$ and $H|_{\mathcal{H}_{\mathrm{ac}}(H)}$ is unitarily equivalent to $H_0|_{\mathcal{H}_{\mathrm{ac}}(H_0)}$.
2. **Asymptotic completeness:** The pair $(H, H_0)$ is **asymptotically complete** if $W_\pm(H, H_0)$ are complete and $\mathcal{H}_{\mathrm{sc}}(H) = \{0\}$, so that

$$
\mathcal{H} = \mathcal{H}_{\mathrm{pp}}(H) \oplus \operatorname{ran} W_+(H, H_0) = \mathcal{H}_{\mathrm{pp}}(H) \oplus \operatorname{ran} W_-(H, H_0):
$$

every state orthogonal to bound states evolves asymptotically as a free state as $t \to \pm\infty$.
3. **Scattering operator:** The **scattering operator** ($S$-matrix) is $S = W_+(H, H_0)^* W_-(H, H_0)$, mapping an incoming free state ($t \to -\infty$) to its outgoing free state ($t \to +\infty$). It is always a contraction on $\mathcal{H}_{\mathrm{ac}}(H_0)$ commuting with $H_0$, and it is a **unitary** operator on $\mathcal{H}_{\mathrm{ac}}(H_0)$ if and only if $\operatorname{ran} W_+(H, H_0) = \operatorname{ran} W_-(H, H_0)$ (in particular, whenever $W_\pm$ are complete).

## Depends on

- [Møller wave operators and the intertwining property](moller-wave-operators-and-intertwining.md)

## Proof depends on

- [Møller wave operators and the intertwining property](moller-wave-operators-and-intertwining.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics III: Scattering Theory*, Academic Press, 1979 (ISBN 978-0-12-585003-2).
- D. R. Yafaev, *Mathematical Scattering Theory: General Theory*, Translations of Mathematical Monographs 105, AMS, 1992. https://doi.org/10.1090/mmono/105.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 12, §12.1, (12.15)–(12.17) and the paragraph after them (completeness, asymptotic completeness and unitarity of the scattering operator).
