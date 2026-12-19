# Pointwise sector bound from the averaged bound

**Lemma (Eremenko and Fryntov, §1, p. 3, (6)).** Let $\mu$ be a Borel probability measure on $\mathbb C$. For $0\le t\le\pi$, write $m(t)=\mu\{z\in\mathbb C\setminus\{0\}:|\operatorname{Arg}z|\le t\}$, with $\operatorname{Arg}$ the principal argument. Suppose that for every $0<a\le\pi$,

$$
\frac{1}{a}\int_0^a m(t)\,dt\le\frac{a}{2\pi}.
$$

Then $m(\alpha)\le 2\alpha/\pi$ for every $0<\alpha<\pi/2$. Indeed, $m$ is nonnegative and nondecreasing by inclusion of sectors, so the estimate at $a=2\alpha$ gives

$$
m(\alpha)\le\frac{1}{\alpha}\int_\alpha^{2\alpha}m(t)\,dt\le\frac{1}{\alpha}\int_0^{2\alpha}m(t)\,dt\le\frac{2\alpha}{\pi}.
$$

## Depends on

- [Principal argument](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md)

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)

## Sources

- A. Eremenko and A. Fryntov, [*Remarks on the Obrechkoff inequality*](https://doi.org/10.1090/proc/12738), *Proceedings of the American Mathematical Society* **144** (2016), no. 2, 703–707. [arXiv:1409.4849v1](https://arxiv.org/abs/1409.4849v1), §1, p. 3, (4)–(6).
