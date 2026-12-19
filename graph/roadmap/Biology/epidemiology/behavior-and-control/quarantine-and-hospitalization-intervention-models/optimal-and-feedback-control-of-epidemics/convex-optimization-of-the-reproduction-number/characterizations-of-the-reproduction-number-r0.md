# Characterizations of the reproduction number R0

This page asks how to write the basic reproduction number $R_0$ of a compartmental epidemic model, linearized at a disease-free equilibrium, as the optimal value of an optimization problem. One problem uses a stability condition and the other is a geometric program.

**Setting.** Linearize a compartmental epidemic model at a disease-free equilibrium that is stable in the absence of new infections. The infected states $x \in \mathbb{R}^n$ obey $\dot x = (F + V)x$, where $F \in \mathbb{R}_{\ge 0}^{n \times n}$ collects new infections and $V$ is Metzler (nonnegative off-diagonal entries) and Hurwitz (all eigenvalues with negative real part). The basic reproduction number is $R_0 = \rho(-F V^{-1})$, where $\rho$ denotes the spectral radius. Write $V = V_{od} - V_d$ with $V_d \ge 0$ diagonal and $V_{od} \ge 0$ with zero diagonal. For a vector $y \in \mathbb{R}^n$, $\operatorname{diag}(y)$ is the diagonal matrix whose diagonal is $y$. $\mathbf{1}_n$ is the vector of $n$ ones. $w > 0$ means that every entry of $w \in \mathbb{R}^n$ is positive, and $\le$ between vectors holds entrywise.

**Theorem.** The basic reproduction number has the stability characterization $R_0 = \inf_{r > 0}\{\, r : F + rV \text{ is Hurwitz} \,\}$ and the geometric program characterization $R_0 = \inf_{r > 0,\ w > 0}\Big\{\, r : \operatorname{diag}(r V_d w)^{-1}\,(F + r V_{od})\,w \le \mathbf{1}_n \,\Big\}$.

The constraint in the geometric program characterization is a posynomial inequality in $(r, w)$ divided by a monomial. So that characterization is a geometric program, and it becomes convex after the change of variables $r = e^{s}$, $w = e^{u}$.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)

## Expansion

For Metzler Hurwitz $H$ and nonnegative $E$, $H + E$ is Hurwitz if and only if $\rho(-EH^{-1}) < 1$. With $H = rV$ and $E = F$ this gives $F + rV$ Hurwitz iff $R_0 < r$, hence the stability characterization. For Metzler matrices, being Hurwitz is equivalent to the existence of $w > 0$ with $(F + rV)w < 0$; a relaxation lemma shows the strict inequality can be replaced by $\le$ without changing the infimum. Splitting $V$ into its diagonal and off-diagonal parts and dividing row by row by $r V_d w$ rewrites $(F + rV)w \le 0$ as the posynomial-over-monomial constraint in the geometric program characterization.

## Sources

- Kevin D. Smith, Francesco Bullo, "Convex Optimization of the Basic Reproduction Number", IEEE Transactions on Automatic Control (2022), 1–8, <https://doi.org/10.1109/tac.2022.3212012>. Published version of arXiv:2109.07643, cited next; locators there refer to the arXiv version.
- Kevin D. Smith, Francesco Bullo, *Convex Optimization of the Basic Reproduction Number*, arXiv 2021. Theorem 1 (Characterizations of $R_0$). <https://doi.org/10.48550/arXiv.2109.07643>
