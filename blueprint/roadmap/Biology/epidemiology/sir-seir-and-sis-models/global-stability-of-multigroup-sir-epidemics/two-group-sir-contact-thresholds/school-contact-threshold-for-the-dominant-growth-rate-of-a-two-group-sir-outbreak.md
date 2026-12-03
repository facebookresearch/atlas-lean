# Dependence of the dominant growth rate of a two-group SIR outbreak on in-school contacts

**Model.** Split a population into a schooling group $1$ and a non-schooling group $2$ with SIR dynamics, transmission rates $\beta_{ij} > 0$ from group $j$ to group $i$, and time measured in units of the infectious period:

$$S_i' = -S_i \sum_{j} \beta_{ij} I_j, \qquad I_i' = S_i \sum_j \beta_{ij} I_j - I_i, \qquad R_i' = I_i \qquad (i = 1,2).$$

Linearizing the infected equations at the start of an outbreak gives $\vec I\,' = (A - \mathrm{Id})\vec I$ with the reproduction matrix

$$A = \begin{pmatrix} a_{11} & a_{12} \\ a_{21} & a_{22} \end{pmatrix} = \begin{pmatrix} \beta_{11} S_1(0) & \beta_{12} S_1(0) \\ \beta_{21} S_2(0) & \beta_{22} S_2(0) \end{pmatrix},$$

whose eigenvalues $\lambda_{\max} > \lambda_{\min}$ are real, and, for initial data $\vec I(0) \ge 0$ with $\vec I(0) \ne 0$, $\vec I(t) = e^{-t}\big(e^{\lambda_{\max} t}\vec W + e^{\lambda_{\min} t}\vec V\big)$ with $\vec W > 0$.

**Theorem.** As a function of the in-school entry $a_{11} \ge 0$, with the other entries fixed and positive,

$$\lambda_{\max}(a_{11}) = \frac{a_{11} + a_{22}}{2} + \sqrt{\Big(\frac{a_{11} - a_{22}}{2}\Big)^2 + a_{12} a_{21}}$$

is increasing and convex, and its slope

$$\lambda_{\max}'(a_{11}) = \frac12 + \frac{a_{11} - a_{22}}{2\sqrt{(a_{11} - a_{22})^2 + 4a_{12}a_{21}}}$$

increases fastest at $a_{11} = a_{22}$, where $\lambda_{\max}''(a_{11}) = 2a_{12}a_{21}\big((a_{11} - a_{22})^2 + 4a_{12}a_{21}\big)^{-3/2}$ is largest. When $a_{22}^2$ is large compared with $a_{12}a_{21}$, the slope rises from near $0$ at $a_{11} = 0$ to near $1$ at $a_{11} = 2a_{22}$, as

$$\lambda_{\max}'(0) = \frac12\Big(1 - \frac{a_{22}}{\sqrt{a_{22}^2 + 4a_{12}a_{21}}}\Big), \qquad \lambda_{\max}'(2a_{22}) = \frac12\Big(1 + \frac{a_{22}}{\sqrt{a_{22}^2 + 4a_{12}a_{21}}}\Big).$$

Quantitatively, for every $\alpha \in \big(0, a_{22}/\sqrt{a_{12}a_{21}}\big)$, writing $c = \sqrt{a_{12}a_{21}}$,

$$\frac{\lambda_{\max}'(a_{22} + \alpha c) - \lambda_{\max}'(a_{22} - \alpha c)}{\lambda_{\max}'(a_{22} - \alpha c) - \lambda_{\max}'(0)} \ge \frac{2\alpha}{\sqrt{4 + \alpha^2} - \alpha},$$

and the same lower bound holds with the denominator replaced by $\lambda_{\max}'(2a_{22}) - \lambda_{\max}'(a_{22} + \alpha c)$. When $a_{22}^2$ is large compared with $a_{12}a_{21}$, the in-school transmission rate consequently has little influence on the epidemic growth rate below, and a strong influence above, the critical value

$$\beta_{11}^* = \beta_{22}\, \frac{S_2(0)}{S_1(0)},$$

the value of $\beta_{11}$ at which $a_{11} = a_{22}$. When $2c < a_{22}$, for any $k > 0$ and the same initial data $\vec I(0) \ge 0$ with $\vec I(0) \ne 0$, the deviation $|I_i(t) - I_i^{0}(t)|$ of the infected curve of each group $i$ from the curve $\vec I^{0}$ for $a_{11} = 0$, caused by raising $a_{11}$ from $0$ to $a_{22} + 2c$, eventually exceeds $k$ times the deviation caused by raising it to $a_{22} - 2c$.

## Remarks

The source states the representation of $\vec I(t)$ with $\vec W > 0$ for every initial value (Lemma A.1); its proof computes $\vec W$ from $\vec I(0)$ and needs $\vec I(0) \ge 0$ with $\vec I(0) \ne 0$, the initial data of an outbreak (for $\vec I(0) = 0$, $\vec W = 0$). It draws the slope $\lambda_{\max}'$ for $a_{12} = a_{21} = 0.5$ and $a_{22} = 8$ (Fig. 4) and takes $a_{22}^2$ to be much larger than $a_{12}a_{21}$, as is realistic (after Theorem A.2, and Appendix D); only then are $\lambda_{\max}'(0)$ and $\lambda_{\max}'(2a_{22})$ near $0$ and $1$. Otherwise the slope need not come near $0$ on $a_{11} \ge 0$: for $a_{12} = a_{21} = 10$ and $a_{22} = 1$, $\lambda_{\max}'(0) = \frac12\big(1 - 1/\sqrt{401}\big) \approx 0.475$, and as $\lambda_{\max}'$ increases, $\lambda_{\max}' > 2/5$ on all of $a_{11} \ge 0$ (a computation from the formula above, not in the source). The source states the comparison of deviations (Corollary A.3) with $\alpha = 2$ in the values $a_{22} \pm \alpha c$ of Theorem A.2, and proves it group by group (Appendix C).

## Expansion

The formula for $\lambda_{\max}$ is the larger root of $\lambda^2 - (a_{11} + a_{22})\lambda + a_{11}a_{22} - a_{12}a_{21} = 0$. In the variable $u = (a_{11} - a_{22})/c$ its derivative is $\lambda_{\max}' = \tfrac12\big(1 + u/\sqrt{u^2 + 4}\big)$, which is point-symmetric about $u = 0$, so increments of $a_{11}$ around $a_{22}$ change the slope much more than the same increments far below it; the ratio bound is an explicit computation in $u$, and the two ratios coincide by this symmetry. Since the dominant exponential term controls $\vec I(t)$ for large $t$, differences in $\lambda_{\max}$ are amplified over time. When $a_{22}^2$ is large compared with $a_{12}a_{21}$, the interpretation is a phase transition: school openings barely matter while in-school contacts are kept below the non-school contact level, which can reconcile studies reaching opposite conclusions on slightly different parameter estimates. Analogous thresholds appear under lockdown and vaccination of non-schooling individuals.

## Sources

- A. Gandolfi, A. Aspri, E. Beretta, K. Jamshad and M. Jiang, "A new threshold reveals the uncertainty about the effect of school opening on diffusion of Covid-19", Scientific Reports 12 (2022) 3012, Methods ("SIR model with two subclasses", "Linear approximation during the initial phase of an outbreak or new strain upsurge", "Dependence of the largest eigenvalue of 2×2 matrices from the first entry", "A phase transition for school opening during an outbreak": system (9), the linearized system (11)–(12), Lemma A.1, Theorem A.2 with Fig. 4, Corollary A.3) and Appendices A–D (their proofs and an application of Theorem A.2), <https://doi.org/10.1038/s41598-022-06540-w>; preprint arXiv:2104.04136v2 (2021), Methods A.2–A.5, with the same numbering of Lemma A.1, Theorem A.2 and Corollary A.3 (its Fig. 6 is Fig. 4), the proofs in Appendices B–D and the application in Appendix E, <https://doi.org/10.48550/arXiv.2104.04136>.
