# Landweber iteration stopped by the discrepancy principle

This node is still to be broken down: its proof uses the operator-convergence prerequisites described under Expansion.

Let $A : X \to Y$ be a bounded linear operator between real Hilbert spaces with $\|A\| \le 1$. For data $y^\delta \in Y$ the *Landweber iteration* is

$$x^\delta_0 = 0, \qquad x^\delta_{k+1} = x^\delta_k + A^*\bigl(y^\delta - A x^\delta_k\bigr) \qquad (k \ge 0),$$

gradient descent with unit step for $\tfrac12 \|A x - y^\delta\|^2$. Let $y^\dagger = A x^\dagger$ be exact data and $y^\delta$ noisy data with $\|y^\delta - y^\dagger\| \le \delta$. For a fixed $\tau > 1$, the *discrepancy principle* stops at the first index

$$k(\delta) = \min\{k \ge 0 : \|y^\delta - A x^\delta_k\| \le \tau \delta\}.$$

**Theorem.** Assume $A$ is injective with dense range and $\delta > 0$.

1. The index $k(\delta)$ is finite.
2. *Monotonicity.* The errors $\|x^\delta_k - x^\dagger\|$ are nonincreasing for $0 \le k \le k(\delta) - 1$: before stopping, each step does not move the iterate away from $x^\dagger$.
3. *Convergence.* $x^\delta_{k(\delta)} \to x^\dagger$ as $\delta \to 0$, uniformly over all data $y^\delta$ with $\|y^\delta - y^\dagger\| \le \delta$.

With exact data the iteration converges to $x^\dagger$. With noisy data and an unbounded inverse, the iterates can first approach $x^\dagger$ and then move away from it (semi-convergence), so stopping is the regularization: in the singular system of $A$, $x^\delta_k = \sum_n s_n^{-1}\bigl(1 - (1 - s_n^2)^k\bigr) \langle y^\delta, u_n \rangle v_n$ when $A$ is compact, a filtered version of the [Picard series](picard-criterion.md) whose filter factors are small for $s_n^2 \ll 1/k$. With $\tau = 2$ and under the source condition $x^\dagger = A^* w$, the stopped iterate also attains the order-optimal rate $\|x^\delta_{k(\delta)} - x^\dagger\| = O(\sqrt{\delta})$.

**Proof sketch.** With residuals $r_k = y^\delta - A x^\delta_k$, $r_{k+1} = (I - A A^*) r_k$ and $\|A\| \le 1$ give $\|r_{k+1}\| \le \|r_k\|$; density of the range gives $r_k = (I - AA^*)^k y^\delta \to 0$, so $k(\delta) < \infty$. Expanding the squared error gives

$$\|x^\delta_k-x^\dagger\|^2-\|x^\delta_{k-1}-x^\dagger\|^2 \le 2(\delta-\|r_k\|)\|r_{k-1}\|.$$

For $1 \le k \le k(\delta)-1$, the residual $r_k$ after the step satisfies $\|r_k\|>\tau\delta>\delta$, giving monotonicity as in Jin's slide 29. This does not assert a decrease on the step entering the stopping index. For convergence along $\delta_j \to 0$, either $k(\delta_j)$ stays bounded along a subsequence, and then the bounded linear maps $R_k : y \mapsto x_k$ and the stopping condition force the limit to solve $A x = y^\dagger$, or $k(\delta_j) \to \infty$, and then monotonicity bounds the next-to-last iterate by a fixed earlier iterate and gives $x^{\delta_j}_{k(\delta_j)-1}\to x^\dagger$. The final update $A^*(y^{\delta_j}-Ax^{\delta_j}_{k(\delta_j)-1})$ tends to zero, so the stopped iterate has the same limit (slide 32).

## Expansion

A good expansion supplies the operator-theoretic prerequisites for residual convergence and exact-data convergence in the general bounded case, rather than relying only on the compact spectral theorem linked below. It separates the residual monotonicity and convergence argument (Jin, slides 26–27), the error monotonicity for $k < k(\delta)$ (slides 28–29), and the two-case consistency proof (slides 30–32), with each result's hypotheses stated before it is used.

- Prove that if $A \colon X \to Y$ is an injective [bounded linear operator](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) between real [Hilbert spaces](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) with dense range and $\|A\| \le 1$, then the exact-data Landweber iterates $R_k y^\dagger = \sum_{j=0}^{k-1} (I - A^* A)^j A^* y^\dagger$ converge to $x^\dagger$ as $k \to \infty$ for every $y^\dagger = A x^\dagger$ (Jin, 2024, Lecture 6, slide 20).
- Prove that $\sup_{\lambda \in [0, 1]} \lambda (1 - \lambda)^k \le (k + 1)^{-1}$ for every integer $k \ge 0$ (stated without proof in Jin, 2024, Lecture 6, slide 22).
- Prove that for a bounded linear operator $A \colon X \to Y$ between real Hilbert spaces with $\|A\| \le 1$ and every integer $k \ge 0$, the linear reconstruction operator $R_k = \sum_{j=0}^{k-1} (I - A^* A)^j A^*$ satisfies $\|R_k\| \le \sqrt{k}$ (Jin, 2024, Lecture 6, slide 23).

## Depends on

- [Singular value expansion of a compact operator](singular-value-expansion-of-a-compact-operator.md), for the filter-factor form of the iterates in the compact case.
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Uniform boundedness principle](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md), for the convergence of the exact-data iterates $R_k y^\dagger \to x^\dagger$ from convergence on a dense set of data.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md), which gives the spectral step when $A$ is compact; the general bounded case requires the operator-convergence prerequisites described under Expansion.
- [Residual monotonicity and convergence of Landweber iteration](landweber-residual-monotonicity-and-convergence.md)
- [Error monotonicity inequality for Landweber iteration before discrepancy stopping](landweber-error-monotonicity.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Sources

- B. Jin, *Computational Inverse Problems*, lecture slides, Chinese University of Hong Kong, autumn 2024, Lecture 6, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect6.pdf>: slide 6 (the Landweber method, Landweber 1951), slides 7–9 (explicit form of the iterates in the singular system), slide 10 and slide 28 (discrepancy principle with $\tau > 1$, monotone decrease of the error and of the residual), slides 26–27 (monotonicity lemma for residuals), slides 30–32 (for $A$ injective with dense range and $\|A\| \le 1$ the discrepancy principle is consistent, with the two-case proof), and slides 33–35 (order optimality under $x^\dagger = A^* w$; the proof uses the threshold $2\delta$, corresponding here to $\tau = 2$).
- M. Benning and M. Burger, Modern regularization methods for inverse problems, *Acta Numerica* 27 (2018), 1–111, preprint <https://arxiv.org/abs/1801.09922>: §6 (Iterative regularization methods), the Landweber iteration, semi-convergence and Definition 6.1 (Morozov's discrepancy principle with $\eta \ge 1$).
- Copy read: Bangti Jin, *Computational Inverse Problems*, lecture slides, Chinese University of Hong Kong, autumn 2024, Lecture 6, <https://www.math.cuhk.edu.hk/course_builder/2425/math6221/lect6.pdf> (PDF of 3 October 2024, SHA-256 c910343a2482f0a7b7b37b58ee9daa0ff45df2fdb781c4035e128f2e300b4ec8): slides 20, 22–23 and 26.
