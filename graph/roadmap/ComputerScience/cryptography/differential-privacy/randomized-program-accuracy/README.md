# Accuracy of randomized programs

An accuracy specification compares the output of a randomized program with the value of a deterministic function. It asks for a probability bound only at inputs sufficiently far from a change in the deterministic answer. Barthe, Chadha, Krogmeier, Sistla and Viswanathan state that checking such a specification is undecidable for general randomized programs, whether the input is given or universally quantified. Section 6 treats restricted program classes separately, with both unconditional results and results conditional on Schanuel's conjecture.

## Accuracy specifications

- [Output law of a randomized program](output-law.md)
- [Distance to disagreement](distance-to-disagreement.md)
- [Accuracy at an input for a fixed tolerance triple](pointwise-accuracy.md)
- [Accuracy over an admissible region](parameterized-accuracy.md)

## Undecidability

- [Undecidability of accuracy at a given input](undecidable-at-an-input.md)
- [Undecidability of accuracy at all inputs](undecidable-at-all-inputs.md)

## The reduction

- [Output at successful termination](termination-output.md)
- [The two-counter reduction for accuracy](counter-machine-reduction.md)

Appendix B uses two inputs and two outputs. Its simulated machine starts with both counters zero. The construction is intended to distinguish halting from nonhalting by the output on input $0$, while the output on input $1$ is always $1$.

## Counter language proposed on the retired page

The [retired page](https://github.com/facebookresearch/atlas-lean/blob/b0456edc809f225a8ec078449350a2d83d03dae5/graph/roadmap/ComputerScience/cryptography/differential-privacy/accuracy-of-randomized-programs-is-undecidable.md) proposed the following language of finite program texts. It is not a grammar specified by Theorem 8 or Appendix B. Each text uses finitely many variables $x$ ranging over $\mathbb N$, including $\mathit{in}$ and $\mathit{out}$. With natural-number literals $n$, its expressions $e$, guards $b$ and commands $c$ are

$$
\begin{aligned}
e &::= n \mid x \mid x+1 \mid x\mathbin{\dot{-}}1,\\
b &::= x=n \mid \neg b \mid b\wedge b,\\
c &::= \mathtt{skip} \mid x:=e \mid x:=\mathtt{coin} \mid c;c\\
  &\quad\mid \mathtt{if}\ b\ \mathtt{then}\ c\ \mathtt{else}\ c \mid \mathtt{while}\ b\ \mathtt{do}\ c.
\end{aligned}
$$

Here $x\mathbin{\dot{-}}1=\max(x-1,0)$. All expressions and guards are deterministic. The only random instruction, $x:=\mathtt{coin}$, assigns $0$ or $1$ with probability $1/2$ each. On input $u\in\{0,1\}$, the initial store has $\mathit{in}=u$ and every other variable zero; the proposed simulation numbers its initial control state $0$. The [output at successful termination](termination-output.md) is the value of $\mathit{out}$; nonterminating runs supply no output. The proposed accuracy instances have bit-valued outputs, the identity as deterministic ideal, discrete input and output distances, and the single admissible triple $(0,0,0)$, independent of the privacy budget.

## Sources

- Gilles Barthe, Rohit Chadha, Paul Krogmeier, A. Prasad Sistla and Mahesh Viswanathan, [“Deciding Accuracy of Differential Privacy Schemes”](https://doi.org/10.1145/3434289), *Proceedings of the ACM on Programming Languages* 5 (POPL), article 8, 2021. Sections 2, 4 and 6 and Appendix B of the [authors' version, arXiv:2011.06404v1](https://arxiv.org/abs/2011.06404v1).
