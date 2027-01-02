# Existence of oracle-access outcome indistinguishable predictors

Let $X \subseteq \{0,1\}^d$ and let $s, q \in \mathbb{N}$ with $d \le s$ and $d \le q$, and let $\mathcal{A}$ be a class of distinguishers implemented by oracle circuits of size $s$ that make at most $q$ oracle calls to the predictor in question. For every distribution $D^*$ of Nature and every $\varepsilon > 0$ there is a predictor $p : X \to [0,1]$ that is $(\mathcal{A}, \varepsilon)$-oracle-access outcome indistinguishable and is computed by a (non-oracle) circuit of size $s \cdot q^{O(1/\varepsilon^2)}$.

## Remarks

The source's claims beyond the statement above. Throughout its Section 5 the source assumes $s \ge d \ge 3w(\varepsilon)$, where $w(\varepsilon)$ is the number of gates in which it computes fixed-precision addition on $[0,1]$, multiplication of such a value by a bit, and projection onto $[0,1]$, each to precision $\Theta(\varepsilon)$; the statement above does not assume this, so for $d < 3w(\varepsilon)$ it goes beyond the source's Theorem 5.4 and is an open target, not a result of the source (arXiv:2011.13426, §5). Circuit size counts gates only: any two-input Boolean gate counts as one, the constants $0$ and $1$ are free, wires may be reused, and each binary digit of $p(x)$ is read off an available wire, so output digits cost no gates of their own. For distinguishers that see only the sampled individual, or also the prediction there, predictors of size $O(s/\varepsilon^2)$ suffice ([No-access OI is multiaccuracy and sample-access OI is multicalibration](outcome-indistinguishability-equivalences.md)); with oracle access and $q \ge 2$ the bound $s\cdot q^{O(1/\varepsilon^2)}$ is exponential in $1/\varepsilon^2$. (arXiv:2011.13426, §1.2)

## Depends on

- [Outcome indistinguishability and its access hierarchy](outcome-indistinguishability.md)

## Proof depends on

None.

## Sources

- C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum, G. Yona, "Outcome Indistinguishability", STOC (2021), arXiv:2011.13426, Theorem 3 (Section 1.2); formal statement and proof Theorem 5.4 (Section 5.2).
