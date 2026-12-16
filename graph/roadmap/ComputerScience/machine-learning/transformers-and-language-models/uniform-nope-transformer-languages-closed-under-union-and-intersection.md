# Uniform NoPE transformers with at most ℓ layers are closed under union and intersection

For every $\ell \ge 1$, the class $\mathsf{NoPE\text{-}AHAT}[\le \ell, \mathsf{U}]$ of languages of transformers with no positional encoding and at most $\ell$ layers, all uniform averaging-hard-attention layers, is closed under union and intersection.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)

## Proof depends on

- [Parallel composition of uniform NoPE transformers](parallel-composition-of-uniform-nope-transformers.md)

## Proof outline

Every vector after the first layer is an output of a ReLU network, hence nonnegative, so a uniform layer whose ReLU network applies $\max(0, \cdot)$ to each coordinate of its own input passes it through unchanged. A transformer with no layers first gets one such layer, which replaces $f_T$ by $\max(0, f_T)$ and so keeps its language. Appending such layers therefore turns a transformer with at most $\ell$ layers into one with exactly $\ell$ layers and the same language. Then [parallel composition](parallel-composition-of-uniform-nope-transformers.md) with a ReLU network for $\max$ or $\min$ of the two outputs gives the union or the intersection.

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix A.2, the paragraph before Lemma A.4, printed p. 15 ("In particular, NoPE-AHAT[≤ ℓ, U] is closed under union and intersection").
