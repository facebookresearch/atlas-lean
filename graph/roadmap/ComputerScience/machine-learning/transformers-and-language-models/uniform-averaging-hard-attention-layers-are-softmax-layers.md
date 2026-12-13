# Uniform averaging-hard-attention layers are softmax layers

A uniform averaging-hard-attention layer, with $K = Q = 0$, computes the same function as the softmax layer with the same maps $Q$, $K$, $V$ and the same ReLU network $N$. Consequently a transformer with only uniform averaging-hard-attention layers is also a softmax attention transformer with the same language, and $\mathrm{NoPE}$-$\mathrm{AHAT}[\mathrm{U}] \subseteq \mathrm{NoPE}$-$\mathrm{SMAT}$, with the same number of layers.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)

## Proof depends on

None.

## Proof outline

All scores are $0$, and both softmax and averaging hard attention give every one of the $n$ positions the weight $1/n$.

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Section 2.1, printed p. 5 ("Note that a uniform-aha is both an aha layer and a softmax layer"), and Section 1, printed p. 2 ($\mathrm{AHAT}[\mathrm{U}]$ "immediately form a subclass" of $\mathrm{SMAT}$).
