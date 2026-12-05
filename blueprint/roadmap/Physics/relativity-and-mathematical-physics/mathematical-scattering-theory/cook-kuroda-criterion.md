# Cook–Kuroda criterion for existence of wave operators

If $(H - H_0)e^{-itH_0}\phi$ has integrable norm as $t \to \pm\infty$ on a dense subset of $\mathcal{H}_{\mathrm{ac}}(H_0)$, then the Møller wave operators $W_\pm(H, H_0)$ exist; this yields existence for short-range potentials.

Let $H_0$ and $H$ be self-adjoint operators on a complex Hilbert space $\mathcal{H}$.

**Theorem (Cook 1957; Hack 1958; Kuroda 1959).** Suppose there exists a subset $\mathcal{D} \subseteq D(H_0) \cap \mathcal{H}_{\mathrm{ac}}(H_0)$ whose linear span is dense in $\mathcal{H}_{\mathrm{ac}}(H_0)$ such that for every $\phi \in \mathcal{D}$ there exists $t_0 \ge 0$ with $e^{-itH_0}\phi \in D(H) \cap D(H_0)$ for all $|t| \ge t_0$ and

$$
\int_{t_0}^{\infty} \|(H - H_0) e^{-itH_0}\phi\|\,dt < \infty \qquad \left(\text{resp. } \int_{-\infty}^{-t_0} \|(H - H_0) e^{-itH_0}\phi\|\,dt < \infty\right).
$$

Then the wave operator $W_+(H, H_0)$ (resp. $W_-(H, H_0)$) exists.

**Corollary (Short-range Schrödinger potentials).** On $L^2(\mathbb{R}^d)$ ($d \ge 1$), let $H_0 = -\Delta$ on $H^2(\mathbb{R}^d)$ and let $H$ be a self-adjoint extension of $-\Delta + V$ on $\mathcal{S}(\mathbb{R}^d)$, where $V \in L^2_{\mathrm{loc}}(\mathbb{R}^d)$ is real-valued and satisfies the exterior decay condition

$$
\int_{|x| \ge R} |V(x)|^2\,(1 + |x|)^{-d + 2 + \varepsilon}\,dx < \infty \quad \text{for some } R > 0,\; \varepsilon > 0
$$

(in particular, any locally $L^2$ potential satisfying $|V(x)| \le C(1 + |x|)^{-1 - \varepsilon}$ for $|x| \ge R$). Then $W_\pm(H, H_0)$ exist on $L^2(\mathbb{R}^d)$.

The proof applies the Duhamel formula

$$
W(t_2)\phi - W(t_1)\phi = i \int_{t_1}^{t_2} e^{isH}(H - H_0)e^{-isH_0}\phi\,ds
$$

and Cauchy completeness on $\mathcal{D}$, then extends by uniform boundedness $\|W(t)\| \le 1$. The short-range exponent $-1 - \varepsilon$ is sharp: for the long-range Coulomb potential $|x|^{-1}$, ordinary Møller wave operators fail to exist and require Dollard's logarithmic phase modification.

## Depends on

- [Møller wave operators and the intertwining property](moller-wave-operators-and-intertwining.md)

## Proof depends on

- [Møller wave operators and the intertwining property](moller-wave-operators-and-intertwining.md)
- [Stone's theorem on one-parameter unitary groups](../unbounded-spectral-theory-and-hamiltonians/stone-theorem-unitary-groups.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics III: Scattering Theory*, Academic Press, 1979 (ISBN 978-0-12-585003-2)., Chapter XI, §XI.3, Theorem XI.4 and §XI.4 (Cook's method and short-range Schrödinger scattering).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 12, §12.1, Theorem 12.6 (Cook–Kuroda criterion and short-range potential corollary).
