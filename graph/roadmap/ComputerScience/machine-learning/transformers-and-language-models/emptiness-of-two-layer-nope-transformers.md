# Emptiness of two-layer transformers without positional encodings is undecidable

Given an average-hard-attention transformer with only uniform attention layers, or a softmax attention transformer, with two attention layers and neither positional encodings nor masking, it is undecidable whether it accepts some word.

**Setting (Sälzer, Köcher, Kozachinskiy, Zetzsche and Lin).** Over an alphabet $\Sigma$ extended by an end marker $\triangleleft$, a *transformer* with $\ell$ layers consists of an input embedding $\iota : \Sigma \cup \{\triangleleft\} \to \mathbb{Q}^{d_1}$, a positional encoding $p$, and attention layers $\lambda_1, \dots, \lambda_\ell$. An attention layer is given by affine maps $Q$, $K$, $V$ and a ReLU network $N$, all with rational coefficients, weights and biases (as in the source), and maps $\vec{x}_1, \dots, \vec{x}_n$ to $\vec{y}_i = N(\vec{x}_i, \vec{a}_i)$ with $\vec{a}_i = \sum_j w(j) V\vec{x}_j$, where $w$ normalizes the scores $\langle K\vec{x}_i, Q\vec{x}_j \rangle$ either by softmax or by *averaging hard attention*, which gives weight $1/|P|$ to each of the $|P|$ maximal scores and $0$ to the others; no masking is applied. A layer is *uniform* if $K$ and $Q$ vanish, so that it averages over all positions. On $w = a_1 \cdots a_n$ the transformer runs its layers on $\iota(a_1) + p(n+1, 1), \dots, \iota(a_n) + p(n+1, n), \iota(\triangleleft) + p(n+1, n)$ and accepts $w$ if the first coordinate of the $(n+1)$-th output vector, at the end marker, is positive. The page assumes this end-marker reading and applies it to the empty word as well; the source's formal definition (Section 2) sets $T(w) = 1$ if and only if $y_n[1] > 0$. It has *no positional encoding* (NoPE) if $p$ is constant, a fixed rational vector. $\mathrm{SMAT}$ denotes transformers with softmax layers only, $\mathrm{NoPE}$-$\mathrm{SMAT}$ those of them whose positional encoding is a constant rational vector, and $\mathrm{NoPE}$-$\mathrm{AHAT}[\mathrm{U}]$ transformers with no positional encoding and uniform averaging-hard-attention layers only.

**Theorem (Sälzer, Köcher, Kozachinskiy, Zetzsche and Lin).** Given a transformer in $\mathrm{NoPE}$-$\mathrm{AHAT}[\mathrm{U}]$ or in $\mathrm{NoPE}$-$\mathrm{SMAT}$, already with two attention layers, it is undecidable whether its language is empty.

## Expansion

A good expansion adds a page for the reduction the source's two-layer construction uses (Appendix B): for every polynomial $p\in\mathbb Z[X_1,\dots,X_m]$ there are quadratic polynomials $q_1,\dots,q_r\in\mathbb Z[X_1,\dots,X_{m+k}]$ such that, for $x\in\mathbb N^m$, $p(x)=0$ if and only if $q_1(x,y)=\dots=q_r(x,y)=0$ for some $y\in\mathbb N^k$, and links it under Proof depends on. It gives a page to the closure, for each number $\ell$ of layers, of the languages of $\mathrm{NoPE}$-$\mathrm{AHAT}[\ell,\mathrm{U}]$ under union and intersection (Section A.2).

## Depends on

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md)
- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Remarks

**The source's version.** Sälzer, Köcher, Kozachinskiy, Zetzsche and Lin state their Theorem 1.4 (Section 1) as: "Given a $\mathsf{NoPE\text{-}AHAT}[\mathsf{U}]$ or $\mathsf{SMAT}$ (with just two attention layers), it is undecidable whether its language is empty" (italics not reproduced).

**The source's claims beyond the statement above.**

For a single attention layer they state their Theorem B.2 (Appendix B): "$\mathsf{NoPE\text{-}AHAT}[\mathsf{\leq 1}]=\mathsf{NoPE\text{-}AHAT}[\mathsf{\leq 1,U}]=\mathsf{QFPA}$", and continue: "This means, with a single attention layer, NoPE-AHAT can recognize precisely those counting properties expressible using quantifier-free Presburger formulas." They add: "However, we leave open whether $\mathsf{SMAT}$ with one attention layer have a decidable emptiness problem." (Appendix B).

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, https://proceedings.iclr.cc/paper_files/paper/2026/hash/2d663ddbad415a8105473a9e7f048da1-Abstract-Conference.html; the definitions of Section 2 and Theorem 1.4 with its proof in the appendix on universality and undecidability, and Theorem B.2 in Appendix B, read in arXiv:2505.11199v3; the quotations under Remarks are read in the proceedings PDF, https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf.
