# Cutoff window and the Peres product condition for reversible Markov chains

A cutoff window $(w_n)$ and the Peres product condition $t_{\mathrm{rel}}^{(n)} = o(t_{\mathrm{mix}}^{(n)})$ are defined to quantify the sharpness of total-variation cutoff for finite Markov chains.

Let $(P_n)_{n \ge 1}$ be a sequence of finite irreducible aperiodic Markov chains with stationary distributions $\pi_n$, worst-case total-variation distances $d_n(t) = \max_x \|P_n^t(x, \cdot) - \pi_n\|_{\mathrm{TV}}$, and mixing times $t_{\mathrm{mix}}^{(n)}(\varepsilon)$ (first time $d_n(t) \le \varepsilon$) (with $t_{\mathrm{mix}}^{(n)} := t_{\mathrm{mix}}^{(n)}(1/4)$). The sequence has **cutoff with window** $(w_n)_{n \ge 1}$ around $(t_n)_{n \ge 1}$ if $w_n = o(t_n)$ and

$$
\lim_{c \to +\infty} \limsup_{n \to \infty} d_n\bigl(\lceil t_n + c w_n \rceil\bigr) = 0, \qquad \lim_{c \to -\infty} \liminf_{n \to \infty} d_n\bigl(\lfloor t_n + c w_n \rfloor\bigr) = 1.
$$

For reversible chains with spectral gap $\gamma_n > 0$ and relaxation time $t_{\mathrm{rel}}^{(n)} = 1/\gamma_n$, the **Peres product condition** is $\gamma_n\, t_{\mathrm{mix}}^{(n)} \to \infty$ (equivalently, $t_{\mathrm{rel}}^{(n)} = o(t_{\mathrm{mix}}^{(n)})$). Because every reversible chain obeys the spectral lower bound

$$
t_{\mathrm{mix}}^{(n)}(\varepsilon) \ge \bigl(t_{\mathrm{rel}}^{(n)} - 1\bigr) \log\left(\frac{1}{2\varepsilon}\right),
$$

total-variation cutoff necessarily implies the product condition (although it is not sufficient for general reversible chains without extra structure).

## Depends on

- [Cutoff for a family of distance profiles](../has-cutoff.md)
- [Being $1/4$-mixed at a given time](../is-mixed-at.md)

## Proof depends on

- [Cutoff for a family of distance profiles](../has-cutoff.md)
- [Being $1/4$-mixed at a given time](../is-mixed-at.md)

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed. (with contributions by E. L. Wilmer), American Mathematical Society (2017), [AMS](https://doi.org/10.1090/mbk/107), Chapter 18, Section 18.1 and Proposition 18.4 (pp. 247–251).
- D. Aldous and P. Diaconis, *Shuffling cards and stopping times*, Amer. Math. Monthly 93 (1986), 333–348, [DOI](https://doi.org/10.1080/00029890.1986.11971821).
