# Van der Corput oscillatory integral lemma

If a smooth real phase `$\phi$` on a bounded interval `$[a, b]$` has `$k$`-th derivative bounded below in magnitude by `$1$`, then the oscillatory integral of `$e^{i\lambda\phi}$` decays at rate `$\lambda^{-1/k}$` uniformly in `$[a, b]$`.

Let `$a < b$` be real numbers, let `$k \ge 1$` be an integer, and let `$\phi \in C^k([a, b]; \mathbb{R})$` satisfy `$|\phi^{(k)}(x)| \ge 1$` for every `$x \in [a, b]$`, with the `$k$`-th derivative taken within `$[a, b]$`. When `$k = 1$`, assume in addition that `$\phi'$`, with the derivative taken within `$[a, b]$`, is monotonic on `$[a, b]$`.

Then there exists a constant `$c_k > 0$` depending only on `$k$` (for instance, `$c_k = 5 \cdot 2^{k-1} - 2$`), independent of `$a$`, `$b$`, `$\phi$`, and `$\lambda$`, such that for every real `$\lambda > 0$`,

$$\left| \int_a^b e^{i \lambda \phi(x)}\,dx \right| \le c_k \lambda^{-1/k}.$$

Moreover, for every amplitude `$\psi \in C^1([a, b]; \mathbb{C})$` and every `$\lambda > 0$`, integration by parts yields

$$\left| \int_a^b e^{i \lambda \phi(x)} \psi(x)\,dx \right| \le c_k \lambda^{-1/k} \left( |\psi(b)| + \int_a^b |\psi'(x)|\,dx \right).$$

Here `$\psi'$` denotes the derivative taken within `$[a, b]$`.

## Sources

- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press (1993), Ch. VIII, §1.2, Proposition 2 and Corollary, pp. 332–334, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929).
