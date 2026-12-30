# Oracle-access outcome indistinguishability is hard if BPP differs from PSPACE

Assume $\mathrm{BPP} \ne \mathrm{PSPACE}$. Then there are $X \subseteq \{0,1\}^{d}$, a distribution $D^*$ that can be sampled in time $\exp(\mathrm{poly}(d))$ and a class of $\mathrm{poly}(d)$ distinguishers running in time $\mathrm{poly}(d)$ such that, for $\varepsilon = 1/\mathrm{poly}(d)$, no predictor running in time $\mathrm{poly}(d)$ is $\varepsilon$-oracle-access outcome indistinguishable.

## Depends on

- [Outcome indistinguishability and its access hierarchy](outcome-indistinguishability.md)

## Proof depends on

None.

## Sources

- C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum, G. Yona, "Outcome Indistinguishability", STOC (2021), arXiv:2011.13426, Theorem 6 (Section 1.2); formal statement Corollary 6.11 (Section 6.3).
