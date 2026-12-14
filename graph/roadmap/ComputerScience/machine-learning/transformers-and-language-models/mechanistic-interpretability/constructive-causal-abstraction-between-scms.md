# Constructive causal abstraction between structural causal models

A constructive $\tau$-abstraction maps a low-level structural causal model to a high-level one via a partition of low-level variables and componentwise surjections that commute with every aligned intervention.

Let $\mathcal{L}$ and $\mathcal{H}$ be deterministic acyclic structural causal models with finite endogenous variable sets $V_\mathcal{L}$ and $V_\mathcal{H}$, exogenous spaces $\mathcal{U}_\mathcal{L}$ and $\mathcal{U}_\mathcal{H}$, and solution maps $\mathcal{L}_\mathbf{x}(u)$ and $\mathcal{H}_\mathbf{y}(v)$ under interventions $\mathrm{do}(\mathbf{X} = \mathbf{x})$ and $\mathrm{do}(\mathbf{Y} = \mathbf{y})$.

A **constructive alignment** from $\mathcal{L}$ to $\mathcal{H}$ consists of:

1. a partition $\Pi = \{\Pi_Y : Y \in V_\mathcal{H}\} \cup \{\Pi_\perp\}$ of $V_\mathcal{L}$ assigning each high-level variable $Y \in V_\mathcal{H}$ a nonempty block $\Pi_Y \subseteq V_\mathcal{L}$ (with $\Pi_\perp$ collecting irrelevant low-level variables);
2. for each $Y \in V_\mathcal{H}$, a surjective map $\tau_Y : \operatorname{Val}(\Pi_Y) \to \operatorname{Val}(Y)$, defining the product map $\tau = (\tau_Y)_{Y \in V_\mathcal{H}} : \operatorname{Val}(V_\mathcal{L}) \to \operatorname{Val}(V_\mathcal{H})$;
3. a surjective map $\tau_{\mathcal{U}} : \mathcal{U}_\mathcal{L} \to \mathcal{U}_\mathcal{H}$ on exogenous settings, and the intervention map $\omega = \omega_\tau$ (Beckers and Halpern, Definition 3.12): $\omega(\mathbf{X} \leftarrow \mathbf{x}) = (\mathbf{Y} \leftarrow \mathbf{y})$ whenever $\tau(\{v \in \operatorname{Val}(V_\mathcal{L}) : v_{\mathbf{X}} = \mathbf{x}\}) = \{w \in \operatorname{Val}(V_\mathcal{H}) : w_{\mathbf{Y}} = \mathbf{y}\}$ (so an intervention on whole aligned blocks $\bigcup_{Y \in S} \Pi_Y$ goes to $Y \leftarrow \tau_Y(\mathbf{x}_{\Pi_Y})$ for $Y \in S$).

The pair $(\tau, \omega)$ is an **exact constructive $\tau$-abstraction** if $\tau(\mathcal{L}_{\mathbf{x}}(u)) = \mathcal{H}_{\omega(\mathbf{x})}(\tau_{\mathcal{U}}(u))$ for every exogenous setting $u \in \mathcal{U}_\mathcal{L}$ and every low-level intervention $\mathbf{x}$ on which $\omega$ is defined.

## Depends on

- [Markovian structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/scm.md)
- [The submodel of the intervention $\mathrm{do}(X_W = w)$](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/do-set.md)
- [Solution of the structural equations](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/solve.md)

## Proof depends on

- [Markovian structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/scm.md)
- [The submodel of the intervention $\mathrm{do}(X_W = w)$](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/do-set.md)
- [Solution of the structural equations](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/solve.md)

## Sources

- S. Beckers and J. Y. Halpern, *Abstracting causal models*, Proceedings of the AAAI Conference on Artificial Intelligence 33(1) (2019), 2678–2685, Definitions 3.12–3.14 and 3.17. <https://doi.org/10.1609/aaai.v33i01.33012678>
- A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, A. Arora, Z. Wu, N. Goodman, C. Potts, and T. Icard, *Causal abstraction: a theoretical foundation for mechanistic interpretability*, Journal of Machine Learning Research 26(83) (2025), 1–64, Definitions 31 and 33. <https://jmlr.org/papers/v26/23-0058.html>
