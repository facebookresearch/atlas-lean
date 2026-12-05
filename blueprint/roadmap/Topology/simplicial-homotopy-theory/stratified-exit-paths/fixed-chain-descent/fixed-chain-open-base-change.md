# Open base change for fixed-chain exit spaces

Let $X\to P$ be conically stratified and $U\subseteq X$ open with the induced stratification. For every chain $\mathbf a=(a_0\leq\cdots\leq a_n)$, the square of Kan complexes

$$\begin{array}{ccc}D_U(\mathbf a)&\longrightarrow&D_X(\mathbf a)\\ \downarrow&&\downarrow\\ \operatorname{Sing}(U_{a_0})&\longrightarrow&\operatorname{Sing}(X_{a_0})\end{array}$$

is a homotopy pullback. The vertical maps evaluate the initial vertex. This holds for chains of any length, including repeated labels, without paracompactness or a chain condition on $P$.

## Depends on

- [Fixed-chain exit simplex space](fixed-chain-space.md)
- [Conical stratification](../conical-stratification.md)

## Proof

Conicality passes to open subspaces: inside an open containing a chart vertex one can take a smaller product of a neighbourhood in the vertex base with a uniform small cone neighbourhood, and rescale in the radial coordinate. Thus the fixed-chain objects on both sides are Kan. At $n=0$ the square is the stratum fibre identity. At $n=1$ replace the two upper corners by their path germs. Passage to germs is a natural weak homotopy equivalence over the initial stratum. The square for germs is the strict open restriction pullback, and computes the homotopy pullback by the Kan fibration of initial evaluation.

For $n\geq2$, split the chain into the first edge and the tail. Write $E_T$ and $C_T$ for their fixed-chain spaces on $T$ and $B_T=\operatorname{Sing}(T_{a_1})$, for $T=U,X$. Then $D_T(\mathbf a)\simeq E_T\times^h_{B_T}C_T$, naturally over the initial stratum. Induction on the tail gives $C_U\simeq B_U\times^h_{B_X}C_X$. Substitution replaces the product over $B_U$ by $E_U\times^h_{B_X} C_X$. Applying the first-edge case to $E_U$ and associating the pullbacks gives precisely $D_X(\mathbf a)\times^h_{\operatorname{Sing}(X_{a_0})}\operatorname{Sing}(U_{a_0})$, with its canonical comparison map from $D_U(\mathbf a)$.

## Proof depends on

- [Fibres of the exit-path simplicial set](../exit-path-stratum-fibre.md)
- [Kan lifting for fixed-label mapping spaces](fixed-chain-kan.md)
- [Passage from an exit edge to its germ](exit-edge-to-germ.md)
- [Open restriction of exit-path germs](open-germ-pullback.md)
- [Splitting a fixed chain at its first edge](fixed-chain-splitting.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Proposition A.7.9 and its proof, pp. 1439–1440. The induction is over the given finite chain, not over the stratifying poset.
