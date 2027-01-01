# Fokker–Planck evolution of the density

For the [feedback model](model-parameters.md), let $U\subseteq\mathbb R^2$ be the region of activity and control pairs $(a,m)$. A real function $P(a,m,t)$ on $\mathbb R^2\times\mathbb R$ is a density evolution on $U$ exactly when all of the following hold:

- The part of $U$ outside its interior has Lebesgue measure zero.
- At every $t>0$, $P$ is nonnegative on $U$ and $\int_U P(a,m,t)\,da\,dm=1$.
- At each such time and every interior point, the two spatial partial derivatives of $P$ exist. For the [currents](probability-currents.md) $J_a,J_m$ of this time slice, all derivatives in the following equation exist and satisfy

    $$\partial_t P=-\partial_m J_m-\partial_a J_a.$$

This equation defines the evolution together with the conditions above. No boundary or initial condition is imposed.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
