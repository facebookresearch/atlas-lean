# Differential transition probability and differential characteristics

For $F:\{0,1\}^n\to\{0,1\}^m$, the probability of the differential $\Delta_{\mathrm{in}}\to\Delta_{\mathrm{out}}$ is the fraction of inputs $x$ with $F(x)\oplus F(x\oplus\Delta_{\mathrm{in}})=\Delta_{\mathrm{out}}$; a characteristic is a sequence of differences through the rounds of an iterated cipher.

Let $n\ge1$, $F:\{0,1\}^n\to\{0,1\}^m$ and $\Delta_{\mathrm{in}}\in\{0,1\}^n$, $\Delta_{\mathrm{out}}\in\{0,1\}^m$. The probability of the differential transition $F:\Delta_{\mathrm{in}}\to\Delta_{\mathrm{out}}$ is

$$
P_F(\Delta_{\mathrm{in}}\to\Delta_{\mathrm{out}})=\frac{\#\{x\in\{0,1\}^n:\ F(x)\oplus F(x\oplus\Delta_{\mathrm{in}})=\Delta_{\mathrm{out}}\}}{2^{n}} ,
$$

the probability over a uniform input $x$. The **difference distribution table** of $F$ lists these probabilities (or counts) for all pairs; it is computed for small components such as S-boxes.

For an iterated cipher with round functions $F_1,\dots,F_r$, a **differential characteristic** is a sequence of differences $\Delta_0,\Delta_1,\dots,\Delta_r$ in which the output difference of each round is the input difference of the next. For a substitution–permutation network, Heys estimates the probability of a characteristic as the product of the probabilities of the difference pairs of its active S-boxes, assuming that the difference pairs in different S-boxes and rounds are independent; this is an estimate, not the exact probability over uniform plaintexts and keys.

See also: [Zero input](differential-transition-prob-zero-input.md), [row sum](sum-differential-transition-prob.md), [even counts](even-differential-transition-count.md), [input translation](differential-transition-prob-xor-input.md).

## Sources

- Howard M. Heys, "A Tutorial on Linear and Differential Cryptanalysis", Cryptologia 26(3):189–221, 2002, Sections 4.1–4.3 (author copy [https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf](https://www.engr.mun.ca/~howard/PAPERS/ldc_tutorial.pdf)).
