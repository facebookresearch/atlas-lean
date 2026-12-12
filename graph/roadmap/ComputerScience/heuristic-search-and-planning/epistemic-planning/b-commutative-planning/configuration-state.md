# The epistemic state of a counter configuration

For a [configuration](two-counter-run.md) $(k,l,m)$, form three disjoint [meta-chains](meta-chains.md) with labels and length parameters $(p_1,k)$, $(p_2,l)$ and $(p_3,m)$, respectively. The atoms $p_1,p_2,p_3,r$ are distinct. Adjoin a new world $w_0$ where none of the atoms holds. Make $w_0$ the sole designated world.

For agent $0$, join $w_0$ to the top $0$-equivalence class of each chain: this is the class containing $a_0$ and $b_0$ of its first triple. Take the equivalence closure together with the chains' original edges. Agents $1$ and $2$ retain their relations within each chain and have no links from $w_0$ except its reflexive loops. Valuations on the chains are unchanged. The resulting pointed model is $\mathrm{META\text{-}S}_{(k,l,m)}$.

## Depends on

- [The run of a two-counter program from zero](two-counter-run.md)
- [Meta-chains for natural numbers](meta-chains.md)
- [Epistemic states for planning](../epistemic-planning-under-b-commutativity.md)

## Proof depends on

None.

## Sources

- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324; [extended version, Appendix B.1.2](https://arxiv.org/pdf/2307.15485v1#page=11), “Integers and configurations,” Figures 4 and 6, and the definition of the instruction-index test immediately before equation (5).
