# Uniform convergence property and eps-representative samples

Fix a hypothesis class $H$, a real-valued loss $\ell$ on hypotheses and examples, and a probability distribution $D$
on the measurable space of examples. A sample $S$ of size $m \ge 1$ is $\varepsilon$-representative if each
$\ell(h,\cdot)$ is integrable under $D$ and
$\sup_{h \in H} \lvert L_S(h) - L_D(h) \rvert \le \varepsilon$, where $L_S$ and $L_D$ are the empirical and expected
risks. The bound means that each deviation is at most $\varepsilon$; for an empty class it is vacuous.

The class $H$ has the uniform convergence property with sample complexity $m^{UC}_H : (0,1)^2 \to \mathbb{N}$ if
for all $\varepsilon, \delta \in (0,1)$, every distribution $D$ and every positive $m \ge m^{UC}_H(\varepsilon, \delta)$,
the set of $\varepsilon$-representative samples must be measurable and have probability at least $1 - \delta$
under the product law $D^m$. This uses ordinary probability, not inner probability.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press, 2014 (author copy), Definitions 4.1 and 4.3. <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>
