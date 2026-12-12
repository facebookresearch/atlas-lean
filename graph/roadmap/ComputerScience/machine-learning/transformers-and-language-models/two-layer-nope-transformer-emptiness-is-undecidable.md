# Emptiness of two-layer transformers without positional encodings is undecidable

Given an average-hard-attention transformer with only uniform attention layers, or a softmax attention transformer, with two attention layers and neither positional encodings nor masking, it is undecidable whether it accepts some word.

Precisely: given a transformer in $\mathrm{NoPE}$-$\mathrm{AHAT}[\mathrm{U}]$ or in $\mathrm{NoPE}$-$\mathrm{SMAT}$ with two attention layers, all its parameters rational, it is undecidable whether its language is empty.

The degree count of the proof is derived here. The source asserts that the zero set of a quadratic system is a semialgebraic language of degree at most $2$ (Appendix B, p. 16). This holds under the Boolean-combination definition, since $q = 0$ if and only if $\neg(q > 0) \wedge \neg(-q > 0)$; the source's own route of Section 3, $-q^2 + 1 > 0$, would double the degree.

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

## Remarks

**The source's version.** Sälzer, Köcher, Kozachinskiy, Zetzsche and Lin state their Theorem 1.4 (Section 1) as: "Given a $\mathsf{NoPE\text{-}AHAT}[\mathsf{U}]$ or $\mathsf{SMAT}$ (with just two attention layers), it is undecidable whether its language is empty" (italics not reproduced).

**The source's claims beyond the statement above.**

For a single attention layer they state their Theorem B.2 (Appendix B): "$\mathsf{NoPE\text{-}AHAT}[\mathsf{\leq 1}]=\mathsf{NoPE\text{-}AHAT}[\mathsf{\leq 1,U}]=\mathsf{QFPA}$", and continue: "This means, with a single attention layer, NoPE-AHAT can recognize precisely those counting properties expressible using quantifier-free Presburger formulas." They add: "However, we leave open whether $\mathsf{SMAT}$ with one attention layer have a decidable emptiness problem." (Appendix B).

## Sources

- Marco Sälzer, Chris Köcher, Alexander Kozachinskiy, Georg Zetzsche and Anthony W. Lin, *The Counting Power of Transformers*, The Fourteenth International Conference on Learning Representations (ICLR 2026), 2026, proceedings PDF <https://proceedings.iclr.cc/paper_files/paper/2026/file/2d663ddbad415a8105473a9e7f048da1-Paper-Conference.pdf>, Theorem 1.4, printed p. 3, with its proof in Section 5.1, printed p. 8, and Appendix B, paragraph "Capturing RE with two layers", printed p. 16; Theorem B.2, printed p. 16, and the open question, printed p. 17. The same paper is arXiv:2505.11199v3.
