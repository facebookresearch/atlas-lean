# Boolean RASP programs on finite words

Fix a finite alphabet $\Sigma$. On a nonempty word $w=w_1\cdots w_n$ over $\Sigma$, a Boolean RASP program operates on Boolean vectors indexed by $[n]=\{1,\ldots,n\}$. Its initial vectors are $Q_\sigma$ for $\sigma\in\Sigma$, with $Q_\sigma(i)=1$ exactly when $w_i=\sigma$. A program is a fixed finite list of instructions, each introducing a fresh vector $P$. A positionwise instruction sets $P(i)$ to a Boolean combination of earlier vector entries at $i$. An attention instruction fixes a mask $M(i,j)$ chosen from true, $j<i$, and $j>i$, and chooses either leftmost or rightmost selection. Its score $S(i,j)$ and value $V(i,j)$ are Boolean combinations of earlier vector entries at $i$ and $j$; its default $D(i)$ is a Boolean combination of earlier entries at $i$ alone. At each $i\in[n]$, the instruction takes the least eligible $j$ for leftmost selection or the greatest eligible $j$ for rightmost selection, where eligibility means $j\in[n]$ and $M(i,j)=S(i,j)=1$. It sets $P(i)$ to $V(i,j)$ at that selected position, or to $D(i)$ if no position is eligible. Boolean combinations may be constant. For language recognition the program designates one of its vectors $Y$ and accepts $w$ exactly when $Y(n)=1$.

## Depends on

- [Masking of unique hard attention](../../../not-yet-classified/transformer-recognizers/pool-mask.md)
- [Tie-breaking rule](../../../not-yet-classified/transformer-recognizers/tie-break.md)

## Proof depends on

None.

## Sources

- A. Yang, D. Chiang, and D. Angluin, "Masked hard-attention transformers recognize exactly the star-free languages", Advances in Neural Information Processing Systems 37 (NeurIPS 2024), doi:10.52202/079017-0327, Section 3.1.
