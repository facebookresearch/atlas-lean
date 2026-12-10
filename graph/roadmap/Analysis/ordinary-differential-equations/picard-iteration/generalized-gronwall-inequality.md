# Generalized Gronwall inequality

Let $T > 0$ and let $\psi, \alpha, \beta : [0, T] \to \mathbb{R}$ be continuous with $\beta(t) \ge 0$ for all $t$. Suppose that

$$\psi(t) \le \alpha(t) + \int_0^t \beta(s) \psi(s) \, ds \qquad \text{for all } t \in [0, T].$$

Then

$$\psi(t) \le \alpha(t) + \int_0^t \alpha(s) \beta(s) \exp\Big( \int_s^t \beta(r) \, dr \Big) ds \qquad \text{for all } t \in [0, T].$$

If moreover $\alpha$ is nondecreasing ($\alpha(s) \le \alpha(t)$ for $s \le t$), then

$$\psi(t) \le \alpha(t) \exp\Big( \int_0^t \beta(s) \, ds \Big) \qquad \text{for all } t \in [0, T].$$

## Related topics

- [Gronwall inequality in integral form](../gronwall-inequality/gronwall-inequality-integral-form.md): the case of constant $\alpha$ and $\beta$, for integrable $\psi \ge 0$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012; author's preliminary version, made available with the publisher's permission, <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, Section 2.4, Lemma 2.7 (generalized Gronwall's inequality), (2.34)–(2.36), p. 42 of that copy.
