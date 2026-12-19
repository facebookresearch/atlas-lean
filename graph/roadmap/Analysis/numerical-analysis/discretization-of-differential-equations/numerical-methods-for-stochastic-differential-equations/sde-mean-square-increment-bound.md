# Mean-square increments of solutions of Lipschitz SDEs

Assume the setting of [Strong solutions of time-dependent Lipschitz SDEs with a random initial value](lipschitz-sde-with-random-initial-value.md): $T > 0$, a real Brownian motion $B$ with continuous paths on $[0, T]$, a $\sigma$-algebra $\mathcal{G}$ independent of $B$ and a $\mathcal{G}$-measurable real initial value $X_0$ with $\mathbb{E}|X_0|^2 < \infty$, and continuous coefficients $a, b : [0, T] \times \mathbb{R} \to \mathbb{R}$ that are Lipschitz in $x$ with constant $L$ and satisfy $|a(t, x)|, |b(t, x)| \le L(1 + |x|)$. Let $X$ be the solution of $dX_t = a(t, X_t)\,dt + b(t, X_t)\,dB_t$ with initial value $X_0$.

**Theorem.** There is a constant $C < \infty$ depending only on $L$ and $T$ such that

$$\mathbb{E}|X_t - X_s|^2 \le C\bigl(1 + \mathbb{E}|X_0|^2\bigr)\,|t - s| \qquad \text{for all } s, t \in [0, T].$$

In particular, if $\mathbb{E}|X_0|^2 \le M$, then $\bigl(\mathbb{E}|X_t - X_s|^2\bigr)^{1/2} \le C'\,|t - s|^{1/2}$ for all $s, t \in [0, T]$, with $C' = \bigl(C(1 + M)\bigr)^{1/2}$ depending only on $L$, $T$ and $M$: the solution is Hölder continuous of exponent $1/2$ in mean square. For $s = t$ both sides are $0$.

## Remarks

The source's claims beyond the statement above.

- Larsson (§1.1, Remark 4, (15)) notes that in the deterministic case $b = 0$ the same proof gives the pathwise Lipschitz bound $|X_t - X_s| \le C|t - s|$. He does not say on what $C$ depends there; the bound is pathwise, and for a random initial value the constant may depend on the sample.

## Depends on

- [Strong solutions of time-dependent Lipschitz SDEs with a random initial value](lipschitz-sde-with-random-initial-value.md)

## Proof depends on

- [Strong solutions of time-dependent Lipschitz SDEs with a random initial value](lipschitz-sde-with-random-initial-value.md), for its moment bound.
- [Itô isometry for progressive integrands](../../../../Probability/stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md), for the stochastic integral over $[s, t]$.
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), in $L^2([s, t])$, for the drift integral over $[s, t]$.

## Sources

- S. Larsson, *Numerical Methods for Stochastic ODEs*, Chalmers University of Technology, Halmstad course notes, revised February 10, 2009, <https://www.math.chalmers.se/~stig/underv/halmstad/NumericalLectureNotes.pdf>: §1.1, Theorem 4, the bound (13) with its proof, and Remark 4, (14)–(15).
