# Kato–Rosenblum trace-class scattering theorem

If two self-adjoint operators $H$ and $H_0$ differ by a trace-class operator, then the Møller wave operators $W_\pm(H, H_0)$ exist and are complete, making the absolutely continuous parts of $H$ and $H_0$ unitarily equivalent.

Let $H_0$ be a (possibly unbounded) self-adjoint operator on a separable complex Hilbert space $\mathcal{H}$, and let $V$ be a bounded self-adjoint operator on $\mathcal{H}$ belonging to the trace class $\mathcal{I}_1(\mathcal{H})$ (meaning $\operatorname{tr}(|V|) < \infty$, where $|V| = (V^* V)^{1/2}$). Set $H = H_0 + V$, which is self-adjoint on $D(H) = D(H_0)$.

**Theorem (Rosenblum 1957; Kato 1957).** If $H - H_0 \in \mathcal{I}_1(\mathcal{H})$, then the Møller wave operators $W_\pm(H, H_0)$ exist and are complete:

$$
\operatorname{ran} W_+(H, H_0) = \operatorname{ran} W_-(H, H_0) = \mathcal{H}_{\mathrm{ac}}(H).
$$

Consequently, the absolutely continuous parts $H|_{\mathcal{H}_{\mathrm{ac}}(H)}$ and $H_0|_{\mathcal{H}_{\mathrm{ac}}(H_0)}$ are unitarily equivalent, and the scattering operator $S = W_+^* W_-$ is unitary on $\mathcal{H}_{\mathrm{ac}}(H_0)$.

By symmetry of the hypothesis ($H_0 - H = -V \in \mathcal{I}_1(\mathcal{H})$), completeness follows immediately once existence is established for all trace-class pairs. The trace-class hypothesis is sharp among Schatten–von Neumann ideals: by the Weyl–von Neumann–Kuroda theorem, for any $p > 1$ every self-adjoint operator admits a perturbation in $\mathcal{I}_p(\mathcal{H})$ with purely point spectrum, destroying $\mathcal{H}_{\mathrm{ac}}$ entirely.

## Depends on

- [Asymptotic completeness and unitarity of the scattering operator](asymptotic-completeness-and-scattering-matrix.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)

## Proof depends on

- [Asymptotic completeness and unitarity of the scattering operator](asymptotic-completeness-and-scattering-matrix.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../Analysis/operator-theory/spectral-theory/trace-class-operators.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../Analysis/operator-theory/spectral-theory/trace-class-ideal-and-cyclic-trace.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics III: Scattering Theory*, Academic Press, 1979 (ISBN 978-0-12-585003-2)., Chapter XI, §XI.3, Theorem XI.8 (Kato–Rosenblum theorem and sharpness via Weyl–von Neumann–Kuroda).
- D. R. Yafaev, *Mathematical Scattering Theory: General Theory*, Translations of Mathematical Monographs 105, AMS, 1992. https://doi.org/10.1090/mmono/105, Chapter 6, §6.2, Theorem 6.2.3 (Kato–Rosenblum theorem).
- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Classics in Mathematics, Springer, 1995. https://doi.org/10.1007/978-3-642-66282-9, Chapter X, §4.4, Theorem 4.4 (trace-class perturbation of absolutely continuous spectra).
