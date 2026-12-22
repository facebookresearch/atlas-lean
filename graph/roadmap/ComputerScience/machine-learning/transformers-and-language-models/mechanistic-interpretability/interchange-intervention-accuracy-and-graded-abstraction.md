# Graded causal abstraction and composition of approximate abstraction error

Measuring causal faithfulness by worst-case or distributional interchange-intervention discrepancy defines an $\alpha$-approximate causal abstraction whose error composes subadditively across abstraction chains.

Let $\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}_3$ be finite probabilistic structural causal models with admissible intervention sets $\mathcal{I}_1, \mathcal{I}_2, \mathcal{I}_3$, equipped with compatible constructive alignments $(\tau_{12}, \omega_{12})$ from $\mathcal{M}_1$ to $\mathcal{M}_2$ satisfying $\omega_{12}(\mathcal{I}_1) \subseteq \mathcal{I}_2$, and $(\tau_{23}, \omega_{23})$ from $\mathcal{M}_2$ to $\mathcal{M}_3$ satisfying $\omega_{23}(\mathcal{I}_2) \subseteq \mathcal{I}_3$. Given a metric $d$ on probability distributions over model outcomes (such as total variation distance), say $(\tau_{12}, \omega_{12})$ is an **$\alpha$-approximate causal abstraction** ($\alpha \ge 0$) if

$$
\sup_{\mathbf{x} \in \mathcal{I}_1} d\!\left((\tau_{12})_\# P_{\mathcal{M}_1, \mathbf{x}},\, P_{\mathcal{M}_2, \omega_{12}(\mathbf{x})}\right) \le \alpha,
$$

where $(\tau_{12})_\#$ denotes pushforward of the interventional law under $\tau_{12}$.

Suppose $d$ satisfies the triangle inequality and is nonexpansive under deterministic pushforwards ($d(\tau_\# P, \tau_\# Q) \le d(P, Q)$, which holds for total variation distance). If $(\tau_{12}, \omega_{12})$ is an $\alpha$-approximate abstraction and $(\tau_{23}, \omega_{23})$ is a $\beta$-approximate abstraction, then the composed alignment $(\tau_{23} \circ \tau_{12}, \omega_{23} \circ \omega_{12})$ is an $(\alpha + \beta)$-approximate causal abstraction from $\mathcal{M}_1$ to $\mathcal{M}_3$.

## Depends on

- [Exact interchange-intervention equivalence characterizes constructive causal abstraction](interchange-intervention-characterizes-causal-abstraction.md)

## Proof depends on

- [Exact interchange-intervention equivalence characterizes constructive causal abstraction](interchange-intervention-characterizes-causal-abstraction.md)

## Sources

- S. Beckers, F. Eberhardt, and J. Y. Halpern, *Approximate causal abstractions*, Proceedings of the 35th Uncertainty in Artificial Intelligence Conference (UAI 2019), PMLR 115, 606–615, Section 3–4. <https://proceedings.mlr.press/v115/beckers20a.html>
- A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, A. Arora, Z. Wu, N. Goodman, C. Potts, and T. Icard, *Causal abstraction: a theoretical foundation for mechanistic interpretability*, Journal of Machine Learning Research 26(83) (2025), 1–64, Section 2.4 (approximate transformation) and Section 3.2 (graded faithfulness). <https://jmlr.org/papers/v26/23-0058.html>
- E. F. Rischel and S. Weichwald, *Compositional abstraction error and a category of causal models*, Proceedings of the 37th Conference on Uncertainty in Artificial Intelligence (UAI 2021), PMLR 161, 1013–1023, Proposition 2.12 (subadditivity of the error under composition, for an error measured with the Jensen-Shannon distance). <https://proceedings.mlr.press/v161/rischel21a.html>
