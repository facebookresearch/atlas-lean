# The Brjuno function is not computable at some Brjuno number

There is an irrational number $x \in (0,1)$ with finite Brjuno function value $\mathcal{B}(x)$ such that no oracle Turing machine computes $\mathcal{B}(x)$ to arbitrary precision from approximations of $x$.

For an irrational $\theta \in (0,1)$ let $\theta_{-1} = 1$, $\theta_0 = \theta$ and $\theta_{i+1} = \{1/\theta_i\}$ (the Gauss map). The *Brjuno function* of Yoccoz is

$$
\mathcal{B}(\theta) = \sum_{n \ge 0} \theta_{-1} \theta_0 \theta_1 \cdots \theta_{n-1} \log \frac{1}{\theta_n} \in (0, +\infty] ,
$$

and the irrationals with $\mathcal{B}(\theta) < +\infty$ are the *Brjuno numbers*, a set of full measure. An *oracle* for $x \in \mathbb{R}$ is a function $\phi$ from $\mathbb{N}$ to the dyadic rationals with $|\phi(n) - x| < 2^{-n}$ for all $n$. A function $f$ is *computable at* $x$ if there is an oracle Turing machine $M^\phi$ that, on input $n$ and with any oracle $\phi$ for $x$, outputs a dyadic $d_n$ with $|f(x) - d_n| < 2^{-n}$.

**Theorem.** There exists an irrational $x \in (0,1)$ with $\mathcal{B}(x) < +\infty$ such that $\mathcal{B}$ is not computable at $x$ (Theorem 5.2 of the source, which applies to $\mathcal{B}$ by Theorem 5.1; the theorem gives a point of the domain at which $\mathcal{B}$ is not computable, and its proof shows that $\mathcal{B}$ is finite there).

The source proves this for a class of generalized Brjuno functions defined by ergodic sampling of expanding interval maps with weights, which by Theorem 5.1 contains $\mathcal{B}$, the first and second Wilton functions and the $\alpha$-continued-fraction Brjuno functions $\mathcal{B}_{\alpha,u,\nu}$ under stated conditions on $u$.

## Depends on

None.

## Proof depends on


- [A long continued-fraction prefix keeps all extensions close](continued-fraction-prefix-stability.md)
- [A late digit replacement gives a controlled Brjuno increase](brjuno-controlled-digit-increase.md)

## Expansion

The common-prefix estimate bounds displacement uniformly in the replacement digit. At a fixed position, the affected summand and hence the full Brjuno value can be made arbitrarily large. At arbitrarily late positions, the uniform upper bound on successive digit increments limits the overshoot at the first digit that crosses a prescribed threshold. Together these estimates give the controlled increase in Lemma 4.1.

For the diagonal construction in Section 5.3, start from the golden mean $g=(\sqrt{5}-1)/2=[1,1,\ldots]$. At each stage, take the first machine in the enumeration that still succeeds with the current oracle, if there is one. Preserve the finitely many oracle answers that fix its output at the chosen precision, and use a controlled increase to make that output wrong. Keep subsequent changes small enough to preserve earlier failures that are witnessed by a finite wrong output with a strict error margin, including those of machines skipped by the selection. A failure by divergence has no such finite witness and needs a separate argument: a machine that waits for the first digit greater than one diverges on the golden mean, yet can succeed after every single later change. The limit argument must show that the nested prefixes determine an irrational $x_\infty$, that the bounds on value increments and partial-sum changes give $\mathcal B(x_\infty)=\lim_i\mathcal B(x_i)<+\infty$, and that the stabilized answers define a valid oracle for $x_\infty$ on which every machine fails. The applicability of the general theorem to $\mathcal B$ is the Gauss-map case of Theorem 5.1.

Separately, Corollary 3.4 realizes every left-computable real $y\ge\mathcal B(g)$ as $\mathcal B(x)$ for a computable irrational $x\in(0,1)$, via Theorem 3.2 and Corollary 3.3. Here left-computable means the limit of a computable nondecreasing sequence of rationals. Finite Brjuno values at computable irrational inputs are left-computable by approximation from the positive partial sums. The realization direction gives noncomputable Brjuno values at computable inputs by taking $y$ left-computable but not computable.

## Sources

- M. Yampolsky and I. O. Shevchenko, "Computability of Brjuno-like functions", Canadian Journal of Mathematics (2025), 1–41, https://doi.org/10.4153/S0008414X2510179X; read in arXiv:2501.04195v1 (the definitions of oracles and computability in Section 2, Corollary 3.4, and Theorems 5.1 and 5.2 of arXiv:2501.04195v1).
