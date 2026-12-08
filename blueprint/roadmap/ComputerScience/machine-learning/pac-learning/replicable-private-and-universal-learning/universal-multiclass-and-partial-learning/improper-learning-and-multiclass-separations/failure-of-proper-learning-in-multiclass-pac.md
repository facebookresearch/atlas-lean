# Failure of proper learning in multiclass PAC classification

In multiclass classification, improper learning strictly separates from proper learning even for qualitative learnability: for every even integer $d \ge 2$ and for $d = \infty$, there exists a class $\mathcal{H}_d$ improperly learnable in $O(\log(1/\delta)/\varepsilon)$ samples for which every proper learner requires $\Omega((d + \log(1/\delta))/\varepsilon)$ samples.

For every even integer $d \ge 2$, let $X_d$ be a $d$-element domain, set $Y_d = 2^{X_d} \cup \{*\}$ (of size $2^d + 1$), define $h_A : X_d \to Y_d$ by $h_A(x) = A$ for $x \in A$ and $h_A(x) = *$ for $x \notin A$, and put $\mathcal{H}_d = \{h_A : A \subseteq X_d,\; |A| = d/2\}$. Forming a disjoint union over all even $d \ge 2$ defines $\mathcal{H}_\infty$ on $X_\infty = \bigsqcup_{d \text{ even}} X_d$ with labels $Y_\infty = \bigcup_{d \text{ even}} 2^{X_d} \cup \{*\}$. Then (Daniely–Shalev-Shwartz Theorem 1 and Appendix D.2):

1. **Improper PAC learnability.** For every even $d \ge 2$ and for $d = \infty$, the improper realizable PAC sample complexity of $\mathcal{H}_d$ is $O\bigl(\frac{\log(1/\delta)}{\varepsilon}\bigr)$ (achieved by the improper learner that predicts $A$ if a non-$*$ label $A$ was observed and predicts $*$ everywhere otherwise).
2. **Proper learning lower bound.** Every proper learning algorithm $\mathcal{A}$ for $\mathcal{H}_d$ (deterministic or randomized, outputting $\mathcal{A}(S) \in \mathcal{H}_d$) has realizable sample complexity

$$
m_{\mathcal{H}_d}^{\mathrm{prop}}(\varepsilon, \delta) = \Omega\left(\frac{d + \log(1/\delta)}{\varepsilon}\right),
$$

proved by placing probability mass $1 - 16\varepsilon$ on a fixed anchor point $x_0 \notin A$ and distributing the remaining $16\varepsilon$ mass uniformly over $A^c \setminus \{x_0\}$ (so a proper learner observing only $*$ labels must still guess a half-sized set $A$). In particular, $\mathcal{H}_\infty$ is PAC learnable yet admits no proper PAC learner at all.

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)

## Proof depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)

## Sources

- A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 287–316, Theorem 1 and Appendix D.2. <https://proceedings.mlr.press/v35/daniely14b.html>
- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Section 1. <https://doi.org/10.1109/FOCS54457.2022.00093>
