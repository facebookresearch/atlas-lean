# Parallel composition of uniform NoPE transformers

Let $T_1$ and $T_2$ be transformers over the same alphabet with no positional encoding and exactly $\ell$ layers each, all uniform averaging-hard-attention layers, and let $N$ be a ReLU network computing a function $\mathbb{Q}^2 \to \mathbb{Q}$. There is a transformer $T_N$ with no positional encoding and exactly $\ell$ uniform averaging-hard-attention layers such that $f_{T_N}(w) = N(f_{T_1}(w), f_{T_2}(w))$ for every word $w$.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)

## Proof depends on

None.

## Proof outline

For $\ell = 0$ both readouts are constants, and $T_N$ embeds their combined output $N(f_{T_1}, f_{T_2})$ at the end marker. Otherwise $T_N$ concatenates the embeddings of $T_1$ and $T_2$ and runs their layers side by side on disjoint components, with the block-diagonal value map; its last layer also applies $N$ to the two first output components.

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Appendix A.2, Lemma A.4 and its proof, printed p. 15.
