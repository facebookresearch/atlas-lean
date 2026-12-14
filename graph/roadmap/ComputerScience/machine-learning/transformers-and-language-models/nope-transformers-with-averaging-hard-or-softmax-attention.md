# Transformers with averaging hard or softmax attention and no positional encoding

Over an alphabet $\Sigma$ extended by an end marker $\triangleleft$, a *transformer* with $\ell$ layers consists of an input embedding $\iota : \Sigma \cup \{\triangleleft\} \to \mathbb{Q}^{d_1}$, a positional encoding $p : \mathbb{N}^2 \to \mathbb{R}^{d_1}$, and attention layers $\lambda_1, \dots, \lambda_\ell$.

- A *ReLU node* computes $x \mapsto \max(0, b + \sum_i w_i x_i)$ with rational weights $w_i$ and bias $b$. A *ReLU layer* is a tuple of ReLU nodes with the same input dimension, and a *ReLU network* is a composition of ReLU layers.
- An *attention layer* is given by affine maps $Q$, $K$, $V$ with rational coefficients and a ReLU network $N$. It maps $\vec{x}_1, \dots, \vec{x}_n$ to $\vec{y}_i = N(\vec{x}_i, \vec{a}_i)$ with $\vec{a}_i = \sum_j w(j) V\vec{x}_j$, where $w$ normalizes the scores $\langle K\vec{x}_i, Q\vec{x}_j \rangle$, $j = 1, \dots, n$, either by softmax or by *averaging hard attention*. Averaging hard attention gives weight $1/|P|$ to each of the $|P|$ maximal scores and $0$ to the others. No masking is applied.
- A layer is *uniform* if $K$ and $Q$ vanish, so that an averaging-hard-attention layer averages over all positions.

On $w = \sigma_1 \cdots \sigma_n$ the transformer runs its layers on $\iota(\sigma_1) + p(n+1, 1), \dots, \iota(\sigma_n) + p(n+1, n), \iota(\triangleleft) + p(n+1, n)$. Write $f_T(w)$ for the first coordinate of the $(n+1)$-th output vector, read at the end marker, also for the empty word. The transformer accepts $w$ if $f_T(w) > 0$, and its language $L(T)$ is the set of words it accepts.

The transformer has *no positional encoding* (NoPE) if $p$ is constant, a fixed rational vector. $\mathsf{SMAT}$ denotes the languages of transformers with softmax layers only, and $\mathsf{NoPE\text{-}SMAT}$ those of such transformers with no positional encoding. $\mathsf{NoPE\text{-}AHAT}[\mathsf{U}]$ denotes the languages of transformers with no positional encoding and only uniform averaging-hard-attention layers, and $\mathsf{NoPE\text{-}AHAT}[\le \ell, \mathsf{U}]$ those of such transformers with at most $\ell$ layers. All transformers here have one attention head per layer.

## Depends on

- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The end marker's vector is "$x_{n+1} = \iota(\$) + p(n + 1, n)$" (Section 2.1, printed p. 5), with the source's $\$$ for the end marker $\triangleleft$.

## Background

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md): general transformer architecture, numeric precision and decoding conventions

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Section 2.1, printed pp. 4–5 (ReLU networks, the normalizers softmax and aha, attention layers, uniform-aha layers, transformers and their classes); Appendix A.1, printed p. 14 (the function $f_T$); Appendix B, proof of Theorem B.2, printed p. 17 (acceptance of $w\triangleleft$).
