# Iterates of a Jordan block with positive eigenvalue

Let $J$ be the Jordan block of size $s\ge 1$ with real eigenvalue $\lambda>0$ and ones on the first superdiagonal. For $z\in\mathbb R^s$, number the coordinates from $0$ to $s-1$. After $i\ge 0$ simultaneous updates $y:=Jy$ from $y=z$, coordinate $a$ is

$$
(J^i z)_a=\sum_{d=0}^{\min(i,s-1-a)}\binom{i}{d}\lambda^{i-d}z_{a+d}
\qquad (0\le a<s).
$$

Here $s,i,a$ are integers. The sum starts with $\lambda^i z_a$ and has just this term when $i=0$ or $a=s-1$.

## Depends on

- [Jordan block](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md)

## Proof depends on

- [Entries of a Jordan block](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block-apply.md)

## Sources

- A. Tiwari, [*Termination of Linear Programs*](https://www.csl.sri.com/users/tiwari/papers/cav04.pdf), CAV 2004, author's copy, §3, block matrices and equation (1) in the proof of Lemma 1 (PDF pp. 6–7), specialized to positive scalar diagonal entries as in §4 (PDF p. 8). The sum omits the zero binomial coefficients for $d>i$.
