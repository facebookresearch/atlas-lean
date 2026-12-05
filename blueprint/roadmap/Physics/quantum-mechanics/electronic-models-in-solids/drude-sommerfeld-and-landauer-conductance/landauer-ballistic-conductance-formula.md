# Landauer formula for coherent ballistic conductance

In a coherent one-dimensional mesoscopic conductor with $M$ spin-degenerate propagating channels and transmission eigenvalues $T_n(E) \in [0,1]$, exact cancellation of group velocity and one-dimensional density of states yields zero-temperature linear conductance $G = \frac{2e^2}{h}\sum_{n=1}^M T_n(E_F)$.

**Theorem.** Consider a coherent elastic scatterer connected to two ideal reflectionless reservoirs $L, R$ at temperature $T > 0$ and chemical potentials $\mu_L = E_F + eV/2$, $\mu_R = E_F - eV/2$ ($e > 0$, $h = 2\pi\hbar > 0$). Suppose the leads support $M \ge 1$ spin-degenerate propagating transverse subbands at energy $E_F$, each with strictly increasing $C^1$ dispersion $E_n(k)$ ($k > 0$) and positive group velocity $v_n(E) = \frac{1}{\hbar}\frac{dE_n}{dk} > 0$, and let $T_n(E) \in [0, 1]$ ($n = 1, \dots, M$) be the eigenvalues of $t^\dagger(E) t(E)$ where $t(E)$ is the $M\times M$ transmission block of the unitary scattering matrix, assumed continuous at $E_F$.

**1. Velocity–density-of-states cancellation.** For each right-moving channel $n$ (per spin), the one-dimensional density of states per unit length is $g_n^+(E) = (2\pi\,dE_n/dk)^{-1} = (h\,v_n(E))^{-1}$, so the product is universal and band-independent:

$$
v_n(E)\,g_n^+(E) = \frac{1}{h}.
$$

**2. Landauer current and linear-response conductance.** Summing over both spin projections ($g_s = 2$) and all $M$ channels gives the net current

$$
I(V, T) = \frac{2e}{h}\sum_{n=1}^M \int_{-\infty}^{\infty} T_n(E)\,\big(f_{\mathrm{FD}}(E; \mu_L, T) - f_{\mathrm{FD}}(E; \mu_R, T)\big)\,dE.
$$

In the linear-response ($V \to 0$) and zero-temperature ($T \to 0^+$) limits, the two-terminal conductance $G = \lim_{T \to 0^+} \lim_{V \to 0} I(V, T)/V$ equals

$$
G = G_0 \sum_{n=1}^M T_n(E_F) = \frac{2e^2}{h}\operatorname{tr}\!\big(t^\dagger(E_F)t(E_F)\big), \qquad G_0 := \frac{2e^2}{h}.
$$

In particular, for a reflectionless ballistic quantum point contact ($T_n(E_F) = 1$ for all $n = 1, \dots, M$), the conductance is quantized in integer steps $G = M\,G_0$.

## Context

Foundational theorem of mesoscopic quantum transport explaining quantized conductance plateaus in quantum point contacts and separating contact resistance $G_0^{-1}$ from bulk scattering.

## Depends on

- [Fermi–Dirac occupation of independent modes](../../../quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md)
- [Semiclassical equations of motion and effective-mass tensor of a Bloch electron](../semiclassical-electron-transport/semiclassical-band-equations-of-motion.md)

## Proof depends on

- [Fermi–Dirac occupation of independent modes](../../../quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md)

## Expansion

The right-moving current from lead $L$ in channel $n$ per spin is

$$
I_n^+ = e\int_{k > 0} v_n(k)\,T_n(E_n(k))\,f_{\mathrm{FD}}(E_n(k); \mu_L, T)\,\frac{dk}{2\pi}.
$$

Changing variables via $dE = \hbar v_n(k)\,dk$ cancels $v_n$ identically and leaves $\frac{e}{h}\int T_n(E) f_{\mathrm{FD}}(E; \mu_L, T)\,dE$. Subtracting the left-moving flux from lead $R$, multiplying by $2$ for spin, differentiating at $V = 0$, and taking $T \to 0^+$ (where $-\partial_E f_{\mathrm{FD}} \to \delta(E - E_F)$ weakly on continuous $T_n$) yields $G = \frac{2e^2}{h}\sum_{n=1}^M T_n(E_F)$.

## Sources

- R. Landauer, "Spatial Variation of Currents and Fields Due to Localized Scatterers in Metallic Conduction", *IBM Journal of Research and Development* 1, 223–231 (1957), [doi.org](https://doi.org/10.1147/rd.13.0223).
- M. Büttiker, "Four-Terminal Phase-Coherent Conductance", *Physical Review Letters* 57, 1761–1764 (1986), [doi.org](https://doi.org/10.1103/PhysRevLett.57.1761).
- S. Datta, *Electronic Transport in Mesoscopic Systems* (Cambridge University Press, 1995), Chapter 2, Eqs. (2.1.6)–(2.1.12), [doi.org](https://doi.org/10.1017/CBO9780511805776).
