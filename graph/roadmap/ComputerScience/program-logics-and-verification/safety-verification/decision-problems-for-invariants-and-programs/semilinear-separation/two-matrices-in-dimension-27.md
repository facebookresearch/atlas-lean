# Closed separation for two matrices in dimension 27 is undecidable

Let $\mathbb{A}\subseteq\mathbb{C}$ be the field of algebraic numbers. No algorithm decides, on input $A,B\in\mathbb{A}^{27\times27}$ and $x,y\in\mathbb{A}^{27}$, whether there is a topologically closed semilinear set $I\subseteq\mathbb{C}^{27}$ such that

$$
x\in I, \qquad AI\subseteq I, \qquad BI\subseteq I, \qquad y\notin I.
$$

Algebraic numbers are given by minimal polynomials and approximations isolating the intended roots. Semilinearity means a finite Boolean combination of linear inequalities with real algebraic coefficients in the real and imaginary parts. Both the dimension and the number of matrices are fixed.

## Depends on

- [Instance of the semilinear invariant problem](../invariants-of-loops/instance.md)
- [Semilinearity in complex space](../invariants-of-loops/is-complex-semilinear.md)
- [Closed separating invariants](../invariants-of-loops/has-closed-separating-invariant.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of infinite Post correspondence with nine pairs](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem-is-unde.md)
- [Closed separation for nine matrices in dimension three](../invariants-of-loops/closed-semilinear-invariants-nine-3x3-matrices.md)
- [Packing preserves closed semilinear separation](closed-separation-under-packing.md)

## Expansion

Use the specific hard family from the proof of Theorem 8 (§4.1), not just its undecidability statement. Record the effective transformation of the word pairs into the [two block matrices](shift-and-apply.md). The reverse transfer in §4.2 (p. 13) simulates the $i$th word matrix $M_i$ on a vector $z$ in the recovered separator by shifting $i-1$ times and then applying $P$:

$$
P S^{i-1} E_0 z=E_0(M_i z) \qquad (1\le i\le 9),
$$

where $S$ is the shift and $E_0$ inserts a vector in block zero. Account for the real spaces in this argument when passing to the formulation of the problem in §3.

## Remarks

The source's claims beyond the statement above.

Fijalkow et al. also give dimension $27$ for the closed version with rational matrices and points and a separator in $\mathbb{R}^{27}$ (Remark 2, p. 4).

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), Remark 2 (p. 4), §§2–3.1 (pp. 5–7), Theorem 9 (p. 7) and §§4.1–4.2 (pp. 10–13).
