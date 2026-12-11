# Unique endemic equilibrium of the network SIS model with media coverage

**Setting.** The [heterogeneous mean-field SIS model with media coverage](heterogeneous-mean-field-sis-model-with-media-coverage.md), with degree classes $k = 1, \dots, n$, edge-infection probability $\Theta$, prevalence $i = \sum_k p(k) i_k$ and threshold $R_0$.

**Theorem.** If $R_0 > 1$, the model has a unique endemic equilibrium $E^* = (i_1^*, \dots, i_n^*, M^*)$ (Theorem 3). At $E^*$ (Eqs. (7), (9) and (8)),

$$M^* = \frac{m_0 + \omega N i^*}{\lambda}, \qquad i_k^* = \frac{a\beta\lambda k\Theta}{a\beta\lambda k\Theta + \mu(a\lambda + k m_0) + \mu k \omega N i^*}, \qquad i^* = \frac{(a\beta\lambda - a\beta\lambda\Theta - \mu m_0)\langle k\rangle\Theta}{a\mu\lambda + \mu\omega N\langle k\rangle\Theta},$$

where $i^* = \sum_k p(k) i_k^*$; $\Theta$ satisfies $0 < \Theta < 1 - \mu m_0/(a\beta\lambda)$ (the sentence after Eq. (8)); and $\Theta$ is the unique positive solution of the self-consistency equation $\Theta = G(\Theta)$, Eq. (10), obtained by substituting (8) and (9) into $\Theta = \langle k\rangle^{-1}\sum_k k p(k) i_k^*$ (Section 3.2, text after Eqs. (11)–(12)).

## Remarks

**The source's version.** Wang, Cao, Jin, Zhang and Sun, Section 3.2, Theorem 3: "If …, system (2) admits a unique endemic equilibrium …." (italics not reproduced; formulas elided; stated after the quote). The same section, after Eq. (8): "which implies that … (the inequality … holds naturally when …)." (formulas elided; stated after the quote). The elided formulas are, in order, $R_0>1$ and $E^*(i_1^*,\dots,i_n^*,M^*)$ in Theorem 3, and $\Theta<1-\frac{\mu m_0}{a\beta\lambda}$, $1-\frac{\mu m_0}{a\beta\lambda}>0$ and $R_0>1$ in the sentence after Eq. (8).

## Depends on

- [Heterogeneous mean-field SIS model with media coverage](heterogeneous-mean-field-sis-model-with-media-coverage.md)

## Sources

- Y. Wang, J. Cao, Z. Jin, H. Zhang, G.-Q. Sun, "Impact of media coverage on epidemic spreading in complex networks", *Physica A* 392(23) (2013) 5824–5835, Section 3.2, Eqs. (5)–(12), Theorem 3 and Remark 3. <https://doi.org/10.1016/j.physa.2013.07.067>; open copy: <https://pmc.ncbi.nlm.nih.gov/articles/PMC7185856/>.
