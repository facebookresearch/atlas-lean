# Generalized Gronwall inequality

Let $T \ge 0$ and $\psi, \alpha, \beta : [0, T] \to \mathbb{R}$, with $\beta \ge 0$, and suppose the integrals below exist as finite integrals. Assume that

$$\psi(t) \le \alpha(t) + \int_0^t \beta(s) \psi(s) \, ds \qquad \text{for all } t \in [0, T].$$

Then

$$\psi(t) \le \alpha(t) + \int_0^t \alpha(s) \beta(s) \exp\Big( \int_s^t \beta(r) \, dr \Big) ds \qquad \text{for all } t \in [0, T].$$

If moreover $\alpha$ is nondecreasing ($\alpha(s) \le \alpha(t)$ for $s \le t$), then

$$\psi(t) \le \alpha(t) \exp\Big( \int_0^t \beta(s) \, ds \Big) \qquad \text{for all } t \in [0, T].$$

## Expansion

Statement prerequisites:

- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)

Proof prerequisites:

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)

## Related topics

- [Gronwall inequality in integral form](../gronwall-inequality/gronwall-inequality-integral-form.md): the case of constant $\alpha$ and $\beta$, for integrable $\psi \ge 0$.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.4, Lemma 2.7, (2.34)–(2.36), p. 42, with the finite integrals understood. The proof on p. 43 gives (2.35); the nondecreasing-$\alpha$ conclusion (2.36) is stated in the lemma; its proof is posed as an exercise in Problem 2.11, p. 48.
