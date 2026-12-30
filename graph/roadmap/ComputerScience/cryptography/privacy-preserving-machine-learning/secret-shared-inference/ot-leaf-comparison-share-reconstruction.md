# Reconstruction of comparison shares at an oblivious-transfer leaf

Let $w\ge 1$ be an integer and let $x,y\in\{0,\ldots,2^w-1\}$ be the sender's and receiver's unsigned blocks, respectively. Let $a,b\in\{0,1\}$ be the sender's masks. Write $\oplus$ for XOR and $[A]$ for the bit that is $1$ if $A$ holds and $0$ otherwise. In two ideal block-choice bit transfers of width $w$, the sender supplies the tables with entries $a\oplus[x<k]$ and $b\oplus[x=k]$, respectively, for $0\le k<2^w$. In both calls the receiver chooses $y$. If $s$ and $t$ are the bits returned by the first and second calls, then for every choice of $x,y,a,b$,

$$(a\oplus s,\ b\oplus t)=([x<y],\ [x=y]).$$

## Proof

The transfer returns the entry indexed by $y$ in each table. XOR with the respective mask cancels that mask, leaving the indicated predicate. The identity holds for each fixed choice of masks, including the independent uniform masks drawn by the protocol.

## Depends on

- [Ideal oblivious transfer with a block choice](ideal-block-choice-bit-ot.md)

## Proof depends on

- [Ideal oblivious transfer with a block choice](ideal-block-choice-bit-ot.md) — the selected-entry rule.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, and Rahul Sharma, “CrypTFlow2: Practical 2-Party Secure Inference,” ACM CCS, 2020. [Author-deposited version](https://arxiv.org/html/2010.06457v1), §3.1, Algorithm 1, lines 5–12, and the leaf case in the correctness argument immediately following it.
