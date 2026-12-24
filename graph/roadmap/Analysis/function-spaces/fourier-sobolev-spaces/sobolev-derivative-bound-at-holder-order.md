# Sobolev norm bound for derivatives at the critical Hölder order

Let $n\ge 1$ and $k\ge 0$ be integers, let $0<\gamma<1$, and put $t=n/2+\gamma$. Take a real $s\ge k+t$ and a tuple $\alpha=(\alpha_1,\ldots,\alpha_n)$ of nonnegative integers with $\sum_{j=1}^n\alpha_j=k$. For $f\in H^s(\mathbb R^n)$, write $D^\alpha f$ for the weak derivative whose Fourier transform is $\bigl(\prod_{j=1}^n(ip_j)^{\alpha_j}\bigr)\widehat f(p)$ almost everywhere, with each zeroth power equal to $1$ and $i$ the imaginary unit. Then $D^\alpha f\in H^t(\mathbb R^n)$ and

$$
\|D^\alpha f\|_{H^t}\le \|f\|_{H^s}.
$$

For $r\ge 0$, the norm convention is $\|g\|_{H^r}=\|(1+|p|^2)^{r/2}\widehat g(p)\|_{L^2(dp)}$, where $|p|$ is the Euclidean norm, $dp$ is Lebesgue measure on $\mathbb R^n$, and the hat denotes the unitary Fourier transform with phase $e^{-ip\cdot x}$.

## Depends on

- [The Fourier Sobolev space $H^s(\mathbb R^n)$](sobolev-space-of-real-order.md)
- [Fourier formula for weak derivatives in $H^s(\mathbb R^n)$](fourier-formula-for-weak-sobolev-derivatives.md)

## Proof depends on

- [Weighted $L^2$ realization of $H^s(\mathbb R^n)$](weighted-fourier-realization.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), ISBN 978-1-4704-1704-8, §7.2, (7.20)–(7.21), the estimate after (7.24), the proof of Theorem 7.14, and Corollary 7.16, pp. 194–197.
