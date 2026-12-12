# The replacement event model

Let $p\in\{p_1,p_2,p_3,r\}$ and $n,m\in\mathbb N$. The event model $\mathrm{META\text{-}REPL}(p,n,m)$ uses the three-agent frame of the [meta-chain](meta-chains.md) of length parameter $m$, now with events in place of worlds. Thus there are $m+1$ triples $(a_t,b_t,c_t)$, including one triple when $m=0$. The horizontal edge of triple $t$ and the edge from the preceding triple to $b_t$ (when $t>0$) carry label $t\bmod 2$; the edge from $b_t$ to $c_t$ carries label $2$. Each agent's relation is the equivalence closure of its edges.

In every triple, using the [path formulas](path-formulas.md) at the **input** index $n$, the preconditions are

$$
\operatorname{pre}(a_t)=p\land\tau_n(p),\qquad
\operatorname{pre}(b_t)=\operatorname{pre}(c_t)=p\land\mu_n(p).
$$

Every event leaves the valuation unchanged.

## Depends on

- [Action models](../../../../Logic/modal-logic/finite-action-models/action-model.md)
- [Meta-chains for natural numbers](meta-chains.md)
- [Path formulas](path-formulas.md)

## Proof depends on

None.

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324; [extended version, Appendix B.1.2, Figure 9](https://arxiv.org/pdf/2307.15485v1#page=12) and the description of the two columns of events in the proof of Lemma B.5(3).
