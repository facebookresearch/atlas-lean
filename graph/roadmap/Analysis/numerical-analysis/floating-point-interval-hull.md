# Floating-point interval hull

Let $F$ consist of the finite representable real values of a fixed bounded binary floating-point format together with $-\infty$ and $+\infty$. Write $\mathcal I_F$ for the family of sets $[a,b]=\{x\in\mathbb R:a\le x\le b\}$ with $a,b\in F$ and $a\le b$ in the extended real order. For any $S\subseteq\mathbb R$, its floating-point interval hull is $\operatorname{Hull}_F(S)=\bigcap\{I\in\mathcal I_F:S\subseteq I\}$. The family being intersected contains $[-\infty,+\infty]=\mathbb R$.

## Depends on

- [Floating-point intervals](floating-point-intervals.md)

## Proof depends on

None.

## Sources

- Sicun Gao, Jeremy Avigad, and Edmund M. Clarke, “δ-Complete Decision Procedures for Satisfiability over the Reals,” LNAI 7364 (2012), author PDF, Section 4.1, Definition 4.1, p. 9, <http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf>.
