# Generalized Gronwall inequality

Let $T \in \mathbb{R}$ and $\psi, \alpha, \beta : [0, T] \to \mathbb{R}$, with $\beta \ge 0$ on $[0, T]$. Integrals are Lebesgue integrals over intervals. Assume that $\beta$ and $\beta\psi$ are integrable on $[0, T]$, that for every $t \in [0, T]$ the function $s \mapsto \alpha(s) \beta(s) \exp\big( \int_s^t \beta(r) \, dr \big)$ is integrable on $[0, t]$, and that

$$\psi(t) \le \alpha(t) + \int_0^t \beta(s) \psi(s) \, ds \qquad \text{for all } t \in [0, T].$$

Then

$$\psi(t) \le \alpha(t) + \int_0^t \alpha(s) \beta(s) \exp\Big( \int_s^t \beta(r) \, dr \Big) ds \qquad \text{for all } t \in [0, T].$$

If moreover $\alpha$ is nondecreasing on $[0, T]$, then

$$\psi(t) \le \alpha(t) \exp\Big( \int_0^t \beta(s) \, ds \Big) \qquad \text{for all } t \in [0, T].$$

No sign condition on $T$ is needed: for $T < 0$ the interval $[0, T]$ is empty and the statement is vacuous. Teschl's Lemma 2.7 below assumes $T \ge 0$ and is the special case $0 \le T$ of this statement.

## Related topics

- [Gronwall inequality in integral form](../gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §2.4, Lemma 2.7, (2.34)–(2.36), p. 42, with the finite integrals understood. The proof on p. 43 gives (2.35); the nondecreasing-$\alpha$ conclusion (2.36) is stated in the lemma; its proof is posed as an exercise in Problem 2.11, p. 48.
