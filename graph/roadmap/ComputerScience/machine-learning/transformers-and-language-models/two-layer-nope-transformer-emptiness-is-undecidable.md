# Emptiness of two-layer transformers without positional encodings is undecidable

Given an average-hard-attention transformer with only uniform attention layers, or a softmax attention transformer, with two attention layers and neither positional encodings nor masking, it is undecidable whether it accepts some word.

Precisely: given a transformer with no positional encoding and only uniform averaging-hard-attention layers, or a softmax transformer with no positional encoding, in either case with two attention layers and all its parameters rational, it is undecidable whether its language is empty.

## Depends on

- [Transformers with averaging hard or softmax attention and no positional encoding](nope-transformers-with-averaging-hard-or-softmax-attention.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Polynomial equations reduce to quadratic systems over the natural numbers](polynomial-equations-reduce-to-quadratic-systems.md)
- [Semialgebraic languages of bounded degree](semialgebraic-languages-of-bounded-degree.md)
- [Semialgebraic languages of degree at most ℓ by uniform NoPE transformers with ℓ layers](bounded-degree-semialgebraic-languages-by-uniform-nope-transformers.md)
- [Uniform averaging-hard-attention layers are softmax layers](uniform-averaging-hard-attention-layers-are-softmax-layers.md)

## Proof outline

By the [DPRM theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md) and the [undecidability of the halting problem](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md), it is undecidable whether a polynomial equation has a solution in $\mathbb{N}^m$, and by the [reduction to quadratic systems](polynomial-equations-reduce-to-quadratic-systems.md), whether a system $q_1 = \dots = q_r = 0$ of polynomials of degree at most $2$ has one. The words whose Parikh image solves the system form a language in $\mathsf{SemiAlg}[\le 2]$, since $q = 0$ exactly when neither $q > 0$ nor $-q > 0$, and it is empty exactly when the system has no solution. The [translation of semialgebraic languages](bounded-degree-semialgebraic-languages-by-uniform-nope-transformers.md) computes a transformer for it with at most two uniform averaging-hard-attention layers. Appending uniform layers whose ReLU networks apply $\max(0, \cdot)$ coordinatewise brings it to exactly two layers with the same language: after the first layer every output is nonnegative and passes through unchanged, and on a transformer with no layers the first such layer replaces $f_T$ by $\max(0, f_T)$. Finally, [uniform layers are softmax layers](uniform-averaging-hard-attention-layers-are-softmax-layers.md) gives the softmax case.

## Remarks

The source's claims beyond the statement above. "$\mathsf{NoPE\text{-}AHAT}[\mathsf{\leq 1}]=\mathsf{NoPE\text{-}AHAT}[\mathsf{\leq 1,U}]=\mathsf{QFPA}$" (Appendix B, Theorem B.2, printed p. 16); "This means, with a single attention layer, NoPE-AHAT can recognize precisely those counting properties expressible using quantifier-free Presburger formulas." (Appendix B, printed p. 16); and "However, we leave open whether $\mathsf{SMAT}$ with one attention layer have a decidable emptiness problem." (Appendix B, printed p. 17).

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Theorem 1.4, printed p. 3, with its proof in Section 5.1, printed p. 8, and Appendix B, paragraph "Capturing RE with two layers", printed p. 16; Theorem B.2, printed p. 16, and the open question, printed p. 17.
