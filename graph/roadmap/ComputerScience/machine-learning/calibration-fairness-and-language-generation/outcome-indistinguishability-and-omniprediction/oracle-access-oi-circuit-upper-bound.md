# Existence of oracle-access outcome indistinguishable predictors

Let $X \subseteq \{0,1\}^d$ and $d \le s, q \in \mathbb{N}$, and let $\mathcal{A}$ be a class of distinguishers implemented by oracle circuits of size $s$ that make at most $q$ oracle calls to the predictor in question. For every distribution $D^*$ of Nature and every $\varepsilon > 0$ there is a predictor $p : X \to [0,1]$ that is $(\mathcal{A}, \varepsilon)$-oracle-access outcome indistinguishable and is computed by a (non-oracle) circuit of size $s \cdot q^{O(1/\varepsilon^2)}$.

For distinguishers that see only the sampled individual, or also the prediction there, predictors of size $O(s/\varepsilon^2)$ suffice ([No-access OI is multiaccuracy and sample-access OI is multicalibration](outcome-indistinguishability-equivalences.md)); with oracle access the bound $s\cdot q^{O(1/\varepsilon^2)}$ is exponential in $1/\varepsilon^2$.

## Depends on

- [Outcome indistinguishability and its access hierarchy](outcome-indistinguishability.md)

## Proof depends on

None.

## Sources

- C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum, G. Yona, "Outcome Indistinguishability", STOC (2021), arXiv:2011.13426, Theorem 3 (Section 1.2); formal statement and proof Theorem 5.4 (Section 5.2).
