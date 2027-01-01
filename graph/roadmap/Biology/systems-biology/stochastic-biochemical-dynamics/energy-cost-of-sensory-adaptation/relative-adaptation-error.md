# Relative adaptation error

Let $a_0$ be the [model's target activity](model-parameters.md). For a real profile $P:\mathbb R^2\to\mathbb R$ on the activity and control plane and a region $U\subseteq\mathbb R^2$, the relative adaptation error is defined when $a_0\ne0$ and $(a,m)\mapsto aP(a,m)$ is Lebesgue integrable on $U$. Its value is

$$\varepsilon=\left|1-\frac{\langle a\rangle}{a_0}\right|,$$

where $\langle a\rangle$ is the [first activity moment](mean-activity.md) on $U$. Otherwise the error is undefined. Neither stationarity nor finite dissipation is required.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
