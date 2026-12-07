# Non-identifiability of causal abstractions from observational probing alone

Two structural models can induce identical input-output behavior and identical joint observational distributions over internal activations while realizing incompatible causal abstractions, proving that observational probing cannot certify causal circuits.

There exist two acyclic deterministic structural causal models (and concrete finite feedforward networks) $\mathcal{L}_1, \mathcal{L}_2$ sharing the same input space $I$, internal representation space $H$, and output space $O$ such that:

1. **Identical observational and behavioral laws.** For every input $b \in I$, $\mathcal{L}_1$ and $\mathcal{L}_2$ produce the exact same internal activation $h_1(b) = h_2(b) \in H$ and the exact same output $o_1(b) = o_2(b) \in O$; in particular, every observational probe $g : H \to Y$ achieves identical accuracy on $\mathcal{L}_1$ and $\mathcal{L}_2$.
2. **Distinct causal abstractions.** For a fixed high-level model $\mathcal{H}$ and surjective feature map $\tau_H : H \to \operatorname{Val}(Y)$, $(\tau_H, \tau_O)$ is an exact constructive causal abstraction of $\mathcal{L}_1$ (achieving interchange intervention accuracy $1$), whereas it fails to be a causal abstraction of $\mathcal{L}_2$ (there exist base and source inputs $b, s \in I$ whose interchange interventions on $H$ disagree).

**Proof (elementary finite witness).** Take $I = \{0, 1\}^2$, $H = \{0, 1\}$, $O = \{0, 1\}$, and let $f(b_1, b_2) = b_1 \oplus b_2$. In $\mathcal{L}_1$, $H = b_1 \oplus b_2$ and $O = H$ (the output reads $H$). In $\mathcal{L}_2$, $H = b_1 \oplus b_2$ and $O = b_1 \oplus b_2$ directly from the inputs, ignoring $H$ (a bypass circuit). Both models satisfy $(H, O) = (b_1 \oplus b_2, b_1 \oplus b_2)$ on every input $b$, so a probe recovers $O$ from $H$ with $100\%$ accuracy in both; yet an interchange intervention on $H$ changes $O$ in $\mathcal{L}_1$ and leaves $O$ unchanged in $\mathcal{L}_2$.

## Depends on

- [Exact interchange-intervention equivalence characterizes constructive causal abstraction](interchange-intervention-characterizes-causal-abstraction.md)
- [Equal observational joints need not determine interventional laws](../../causal-inference/causal-witnesses-observational-equivalence-and-s/equal-joint-interventions-differ.md)

## Proof depends on

- [Exact interchange-intervention equivalence characterizes constructive causal abstraction](interchange-intervention-characterizes-causal-abstraction.md)
- [Equal observational joints need not determine interventional laws](../../causal-inference/causal-witnesses-observational-equivalence-and-s/equal-joint-interventions-differ.md)

## Sources

- S. Beckers and J. Y. Halpern, *Abstracting causal models*, Proceedings of the AAAI Conference on Artificial Intelligence 33(1) (2019), 2678–2685, Section 3. <https://doi.org/10.1609/aaai.v33i01.33012678>
- A. Geiger, H. Lu, T. Icard, and C. Potts, *Causal abstractions of neural networks*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 9574–9586, Section 1–2. <https://proceedings.neurips.cc/paper/2021/hash/4f5c422f4d49a5a807eda27434231040-Abstract.html>
