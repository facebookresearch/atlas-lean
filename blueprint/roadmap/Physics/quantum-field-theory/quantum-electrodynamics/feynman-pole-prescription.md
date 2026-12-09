# Feynman's pole prescription sends positive energies forward and negative energies backward in time

**Theorem.** Let $E>0$ and $0<\delta<E$ be real, and set $E_\delta=E-i\delta$. For each real time $t$, the function $p\mapsto e^{-ipt}/(p^2-E_\delta^2)$ is Lebesgue integrable on the real line. Its normalised integral is

$$
K_\delta(t)=\frac{1}{2\pi}\int_{\mathbb R}\frac{e^{-ipt}}{p^2-E_\delta^2}\,dp
=-\frac{i}{2E_\delta}e^{-iE_\delta|t|}.
$$

As $\delta\to0^+$, these kernels converge to $K_0(t)=-i e^{-iE|t|}/(2E)$ pointwise and uniformly on every bounded set of times, but not uniformly on all of $\mathbb R$.

The unique denominator zero in the lower half-plane is $E-i\delta$; the unique one in the upper half-plane is $-E+i\delta$. For $t>0$, the exponential factors in $K_\delta(t)$ and $K_0(t)$ are $e^{-iE_\delta t}$ and $e^{-iEt}$, respectively. For $t<0$, they are $e^{iE_\delta t}$ and $e^{iEt}$.

## Remarks

The source's claims beyond the statement above. Feynman describes negative-energy states as “waves traveling away from the external potential backwards in time” (abstract).

## Sources

- R. P. Feynman, [“The Theory of Positrons”](https://doi.org/10.1103/PhysRev.76.749), *Physical Review* **76** (1949), 749–759. Physical motivation: Eq. (17), p. 752, and §6, Eqs. (31)–(33), p. 757. [CaltechAUTHORS journal scan](https://authors.library.caltech.edu/records/vysv7-c2b63).
