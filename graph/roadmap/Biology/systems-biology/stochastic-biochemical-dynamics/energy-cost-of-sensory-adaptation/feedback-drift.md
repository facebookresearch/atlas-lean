# Activity and control drifts

For the [feedback model](model-parameters.md) at fixed stimulus $s$, let $a_0$ be the target activity, $\beta$ the feedback parameter and $G$ the mean response. With rates $\omega_a,\omega_m$ and diffusivities $\Delta_a,\Delta_m$, put $C=\Delta_m\omega_a/(\Delta_a\omega_m)$.

At activity $a$ and control $m$ in $\mathbb R$, the noise-free velocity $F=(F_a,F_m)$ is

$$\begin{aligned}
F_a(a,m,s)&=-\omega_a\,[a-G(s,m)],\\
F_m(a,m)&=-\omega_m(a-a_0)\,[\beta-(1-\beta)\,C\,\partial_m G(s,m)].
\end{aligned}$$

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
