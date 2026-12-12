# Transformers with averaging hard or softmax attention and no positional encoding

Over an alphabet $\Sigma$ extended by an end marker $\triangleleft$, a *transformer* with $\ell$ layers consists of an input embedding $\iota : \Sigma \cup \{\triangleleft\} \to \mathbb{Q}^{d_1}$, a positional encoding $p$, and attention layers $\lambda_1, \dots, \lambda_\ell$.

- A *ReLU node* computes $x \mapsto \max(0, b + \sum_i w_i x_i)$ with rational weights $w_i$ and bias $b$. A *ReLU layer* is a tuple of ReLU nodes with the same input dimension, and a *ReLU network* is a composition of ReLU layers.
- An *attention layer* is given by affine maps $Q$, $K$, $V$ with rational coefficients and a ReLU network $N$. It maps $\vec{x}_1, \dots, \vec{x}_n$ to $\vec{y}_i = N(\vec{x}_i, \vec{a}_i)$ with $\vec{a}_i = \sum_j w(j) V\vec{x}_j$, where $w$ normalizes the scores $\langle K\vec{x}_i, Q\vec{x}_j \rangle$, $j = 1, \dots, n$, either by softmax or by *averaging hard attention*. Averaging hard attention gives weight $1/|P|$ to each of the $|P|$ maximal scores and $0$ to the others. No masking is applied.
- A layer is *uniform* if $K$ and $Q$ vanish, so that an averaging-hard-attention layer averages over all positions.

On $w = a_1 \cdots a_n$ the transformer runs its layers on $\iota(a_1) + p(n+1, 1), \dots, \iota(a_n) + p(n+1, n), \iota(\triangleleft) + p(n+1, n)$. Write $f_T(w)$ for the first coordinate of the $(n+1)$-th output vector, at the end marker. The transformer accepts $w$ if $f_T(w) > 0$, and its language $L(T)$ is the set of words it accepts. This end-marker reading is applied to the empty word as well; the source's formal definition (Section 2) sets $T(w) = 1$ if and only if $y_n[1] > 0$, and its appendix reads acceptance at the end marker. The source's prose in Section 2.1 is itself inconsistent, saying that acceptance checks the last vector while its example checks $t \cdot v_1$ (p. 4). Reading acceptance at the end marker, for the empty word as well, is what lets the semialgebraic languages containing the empty word be accepted; the undecidability of emptiness holds under either reading.

The transformer has *no positional encoding* (NoPE) if $p$ is constant, a fixed rational vector. $\mathrm{SMAT}$ denotes the languages of transformers with softmax layers only, and $\mathrm{NoPE}$-$\mathrm{SMAT}$ those of such transformers with no positional encoding. $\mathrm{NoPE}$-$\mathrm{AHAT}[\mathrm{U}]$ denotes the languages of transformers with no positional encoding and only uniform averaging-hard-attention layers, and $\mathrm{NoPE}$-$\mathrm{AHAT}[\le \ell, \mathrm{U}]$ those of such transformers with at most $\ell$ layers. All transformers here have one attention head per layer.

## Depends on

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md)
- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Section 2.1, printed pp. 4–5 (ReLU networks, the normalizers softmax and aha, attention layers, uniform-aha layers, transformers and their classes); Appendix A.1, printed p. 14 (the function $f_T$); Appendix B, proof of Theorem B.2, printed p. 17 (acceptance of $w\triangleleft$).
