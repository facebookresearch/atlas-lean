# Failure of proper learning in multiclass PAC classification

In multiclass classification, improper learning strictly separates from proper learning in sample complexity: for every even integer $d \ge 4$, there exists a class $\mathcal{H}_d$ improperly learnable in $O(\log(1/\delta)/\varepsilon)$ samples for which every proper learner requires $\Omega((d + \log(1/\delta))/\varepsilon)$ samples.

For every even integer $d \ge 2$, let $X_d$ be a $d$-element domain, set $Y_d = 2^{X_d} \cup \{*\}$ (of size $2^d + 1$), define $h_A : X_d \to Y_d$ by $h_A(x) = A$ for $x \in A$ and $h_A(x) = *$ for $x \notin A$, and put $\mathcal{H}_d = \{h_A : A \subseteq X_d,\; |A| = d/2\}$. Take the sets $X_d$ pairwise disjoint, put $X_\infty = \bigsqcup_{d \text{ even}} X_d$ and $Y_\infty = \bigcup_{d \text{ even}} 2^{X_d} \cup \{*\}$, extend each $h_A$ with $A \subseteq X_d$ to $X_\infty$ by the value $*$ outside $X_d$, and let $\mathcal{H}_\infty$ be the set of these extended $h_A$ with $|A| = d/2$, over all even $d \ge 2$. Then (Daniely–Shalev-Shwartz Theorem 1 and Appendix D.2):

1. **Improper PAC learnability.** For every even $d \ge 2$ and for $d = \infty$, the improper realizable PAC sample complexity of $\mathcal{H}_d$ is $O\bigl(\frac{\log(1/\delta)}{\varepsilon}\bigr)$ (achieved by the improper learner that outputs $h_A$ if a non-$*$ label $A$ was observed and the constant function $*$ otherwise).
2. **Proper learning lower bound.** For every even $d \ge 4$, every proper learning algorithm $\mathcal{A}$ for $\mathcal{H}_d$ (a deterministic map of the sample with $\mathcal{A}(S) \in \mathcal{H}_d$) has realizable sample complexity

$$
m_{\mathcal{H}_d}^{\mathrm{prop}}(\varepsilon, \delta) = \Omega\left(\frac{d + \log(1/\delta)}{\varepsilon}\right),
$$

proved by placing probability mass $1 - 16\varepsilon$ on a fixed anchor point $x_0 \notin A$ and distributing the remaining $16\varepsilon$ mass uniformly over $A^c \setminus \{x_0\}$ (so a proper learner observing only $*$ labels must still guess a half-sized set $A$).

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)

## Proof depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)

## Sources

- A. Daniely and S. Shalev-Shwartz, *Optimal learners for multiclass problems*, Proceedings of the 27th Conference on Learning Theory (COLT 2014), PMLR 35, 287–316, Theorem 1 and Appendix D.2. <https://proceedings.mlr.press/v35/daniely14b.html> Theorem 1 is stated for every $1 \le d \le \infty$; the page states the lower bound of item 2 for even $d \ge 4$ only.
- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Section 1. <https://doi.org/10.1109/FOCS54457.2022.00093>
