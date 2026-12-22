# Discounted local time of the reflected process up to its first passage

Let $X$ be a [spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md) started at $0$, with $q$-scale function $W^{(q)}$ for some $q > 0$, and assume $W^{(q)}$ is continuously differentiable on $(0, \infty)$. Let $S_t = \sup_{s \le t} X_s \vee 0$, let $Y = S - X$ be $X$ reflected at its running supremum, and for $a > 0$ let $\hat\tau_a = \inf\{t \ge 0 : Y_t > a\}$. Then

$$E_0\Bigl[\int_0^{\hat\tau_a} e^{-qt}\, dS_t\Bigr] = \frac{W^{(q)}(a)}{W^{(q)\prime}(a)}.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-process.md): $X$.
- [Scale functions of a spectrally negative Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/scale-function.md): $W^{(q)}$.

## Proof depends on

The first source does not derive the identity: it quotes it, as shown by excursion theory, from the proof of Theorem 1 of Avram, Kyprianou and Pistorius (2004) (not read; unverified), the second entry under Sources.

## Sources

- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, proof of Proposition 1, identity (3.13).
- F. Avram, A. E. Kyprianou and M. R. Pistorius, "Exit problems for spectrally negative Lévy processes and applications to (Canadized) Russian options", *Annals of Applied Probability* 14:215–238, 2004, proof of Theorem 1 (not read; unverified).
