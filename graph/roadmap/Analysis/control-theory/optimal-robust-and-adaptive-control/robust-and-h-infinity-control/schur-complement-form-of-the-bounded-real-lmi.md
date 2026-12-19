# Schur-complement form of the bounded-real LMI

**Lemma (Boyd et al., equations (2.39) and (2.41)).** Let $n,p$ be positive integers and let $A\in\mathbb{R}^{n\times n}$, $B\in\mathbb{R}^{n\times p}$, $C\in\mathbb{R}^{p\times n}$, and $D\in\mathbb{R}^{p\times p}$. For a symmetric positive-definite $P\in\mathbb{R}^{n\times n}$, put

$$
X=A^\top P+PA+C^\top C,\qquad Y=PB+C^\top D,\qquad R=I_p-D^\top D,
$$

where $I_p$ is the $p\times p$ identity and $R^\dagger$ denotes the Moore–Penrose inverse of $R$. Then the block inequality

$$
\begin{bmatrix}X&Y\\Y^\top&-R\end{bmatrix}\preceq 0
$$

holds if and only if

$$
R\succeq 0,\qquad Y(I_p-RR^\dagger)=0,\qquad X+YR^\dagger Y^\top\preceq 0.
$$

Here $\succeq 0$ and $\preceq 0$ denote positive and negative semidefiniteness, respectively.

**Proof.** Negate the block matrix in equation (2.39) and apply the nonstrict Schur-complement criterion of equation (2.41) with upper-left block $-X$, off-diagonal block $-Y$, and lower-right block $R$. The reduced inequality is $-X-YR^\dagger Y^\top\succeq 0$, and the two remaining conditions are exactly the stated conditions on $R$ and $Y$.

## Sources

- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and Control Theory*, SIAM, 1994, <https://web.stanford.edu/~boyd/lmibook/lmibook.pdf>, §2.7.3, equation (2.39), p. 26, and Notes and References, “Schur complements for nonstrict inequalities,” equation (2.41), p. 28.
