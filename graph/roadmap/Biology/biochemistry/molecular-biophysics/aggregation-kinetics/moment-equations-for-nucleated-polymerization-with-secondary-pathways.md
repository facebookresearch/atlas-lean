# Moment equations for nucleated polymerization with secondary pathways

The principal moment equations of Cohen et al. for nucleated polymerization with secondary pathways are a closed pair of ordinary differential equations for the number and mass concentrations of filaments, driven by the free monomer concentration. This page defines the pair as a reduced model; it does not assert that the exact moments of a solution of the master equation satisfy it, nor that solutions exist or are unique.

**Definition.** Let $n_c, n_2$ be integers with $2 \le n_c \le n_2$, let the rate constants $k_+, k_{\mathrm{off}}, k_-, k_2, k_n$ and the total monomer concentration $m_{\mathrm{tot}}$ be nonnegative, and let $T \subseteq \mathbb{R}$ be a set of times. The ordering $n_c \le n_2$ is a restriction of this definition; the source allows the secondary nucleus size to differ from the critical size without it. For concentrations $f(t, j)$ of filaments of integer length $j$, write

$$P(t) = \sum_j f(t, j), \qquad M(t) = \sum_j j\,f(t, j), \qquad m(t) = m_{\mathrm{tot}} - M(t)$$

for the filament number, filament mass and free monomer concentrations. A trajectory $f$ satisfies the **reduced moment model** when, at every $t \in T$:

- $f(t, j) \ge 0$ for every $j$, and $f(t, j) = 0$ for $j < n_c$;
- the families $\bigl(f(t, j)\bigr)_j$ and $\bigl(j\,f(t, j)\bigr)_j$ are summable, and $P(t)$, $M(t)$ and $m(t)$ are nonnegative;
- $P$ and $M$ are differentiable at $t$, with

$$\frac{dP}{dt} = k_-\bigl[M(t) - (2n_c - 1)P(t)\bigr] + k_2m(t)^{n_2}M(t) + k_nm(t)^{n_c},$$

$$\frac{dM}{dt} = 2\Bigl[m(t)k_+ - k_{\mathrm{off}} - k_-\frac{n_c(n_c - 1)}{2}\Bigr]P(t) + n_2k_2m(t)^{n_2}M(t) + n_ck_nm(t)^{n_c}.$$

After substituting $m = m_{\mathrm{tot}} - M$, the right-hand sides depend only on $P$, $M$ and the constant parameters. The pair is the reduced model obtained by neglecting the critical-size depolymerization contribution proportional to $k_{\mathrm{off}}f(t, n_c)$ against primary and secondary seed creation.

## Remarks

The source's claims beyond the statement above. Section II: "The basic nucleation-elongation-fragmentation kinetics of an ensemble of polymers is governed by the master equation for the time evolution of the concentrations $f(t, j)$ of chains of length $j$:"

$$\partial_t f(t, j) = 2m(t)k_+f(t, j-1) - 2m(t)k_+f(t, j) + 2k_{\mathrm{off}}f(t, j+1) - 2k_{\mathrm{off}}f(t, j) - k_-(j-1)f(t, j) + 2k_-\sum_{i=j+1}^\infty f(t, i) + k_2m(t)^{n_2}\sum_{i=n_c}^\infty i f(t, i)\,\delta_{j,n_2} + k_nm(t)^{n_c}\delta_{j,n_c}$$

$$\frac{dm(t)}{dt} = -\frac{d}{dt}\Bigl[\sum_{j=n_c}^\infty j\cdot f(t, j)\Bigr]$$

(Eqs. (2) and (3)). Section II A: "The kinetic equations for the first two moments, the number and mass concentrations [Eqs. (4) and (5)] can be found by taking the sum over $j$ from $n_c$ to $\infty$ on both sides of Eq. (2)"; after Eq. (6): "where the contribution ~ $k_{\mathrm{off}} f(t, n_c)$ to the growth kinetics due to the destruction of fibrils through depolymerisation, $k_{\mathrm{off}}$, has been neglected in front of the creation of new seeds through primary and secondary nucleation"; and before Eq. (7): "The equation governing the dynamics of $M(t)$ can be found similarly".

## Sources

- S. I. A. Cohen et al., "Nucleated polymerization with secondary pathways. I. Time evolution of the principal moments", *The Journal of Chemical Physics* 135(6) (2011), 065105, [doi.org](https://doi.org/10.1063/1.3608916). Cited from the authors' accepted manuscript in PubMed Central, [pmc.ncbi.nlm.nih.gov](https://pmc.ncbi.nlm.nih.gov/articles/PMC5017532/): the Introduction, after Eq. (1), for the definition of $m_{\mathrm{tot}}$; Eqs. (2)–(7); the text after Eq. (3) on the condition $f(t, j) = 0$ for $j < n_c$ and on the nucleus size $n_2$; the text after Eq. (6); and Section IV A for $m(t) = m_{\mathrm{tot}} - M(t)$.
