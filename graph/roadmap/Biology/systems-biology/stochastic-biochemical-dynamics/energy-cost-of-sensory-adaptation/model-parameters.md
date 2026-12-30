# Parameters of the Langevin feedback model

The state consists of an output activity $a$ and a slower control variable $m$, both real. Fix a real stimulus $s$, a constant target activity $a_0\in\mathbb R$ and a feedback parameter $\beta\in\mathbb R$. The activity response rate $\omega_a$ and the adaptation rate $\omega_m$ satisfy $0<\omega_m<\omega_a$. The intended regime is $\omega_m\ll\omega_a$, with no prescribed separation factor. The diffusivities $\Delta_a,\Delta_m$ are positive, with noise strengths $2\Delta_a,2\Delta_m$.

The mean response $G:\mathbb R^2\to\mathbb R$ is jointly differentiable. At the fixed stimulus, $G(s,\cdot)$ is twice continuously differentiable and, for every $m\in\mathbb R$,

$$\partial_m G(s,m)>0,\qquad \partial_s G(s,m)<0.$$

Fixing the stimulus, positivity of the rates and diffusivities, and twice continuous differentiability in the control variable are modelling conventions.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
