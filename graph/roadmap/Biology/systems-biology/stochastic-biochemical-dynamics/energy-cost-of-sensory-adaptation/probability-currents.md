# Activity and control probability currents

For a real profile $P:\mathbb R^2\to\mathbb R$, take the [drift](feedback-drift.md) components $F_a,F_m$ at fixed stimulus and [diffusivities](model-parameters.md) $\Delta_a,\Delta_m$. At each activity and control pair $(a,m)\in\mathbb R^2$, the two current components, in this order, are

$$J_a=F_aP-\Delta_a\,\partial_a P,\qquad J_m=F_mP-\Delta_m\,\partial_m P.$$

Each partial derivative holds the other coordinate fixed and takes the value zero where that derivative does not exist.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
