# Detailed balance and the feedback parameter

Let $F_a,F_m$ be the activity and control components of the [drift](feedback-drift.md) in the [feedback model](model-parameters.md), with positive rates and diffusivities $\Delta_a,\Delta_m$. At the fixed stimulus $s$ the mean response has strictly positive control derivative. At every activity and control pair $(a,m)\in\mathbb R^2$, the weighted derivative condition for detailed balance holds exactly when the feedback parameter $\beta$ is zero:

$$\Delta_m\,\partial_m F_a(a,m,s)=\Delta_a\,\partial_a F_m(a,m)\quad\Longleftrightarrow\quad\beta=0.$$

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
