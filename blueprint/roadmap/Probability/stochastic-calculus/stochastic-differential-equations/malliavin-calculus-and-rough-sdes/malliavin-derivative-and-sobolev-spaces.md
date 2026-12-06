# Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$

The Malliavin derivative $D$ is defined on smooth cylindrical Wiener functionals $F = f(W(h_1), \dots, W(h_m))$ along the Hilbert space $H$ of an isonormal Gaussian process (the Cameron–Martin space on Wiener space), generating the Gaussian Sobolev spaces $\mathbb{D}^{k,p}$.

Let $W = \{W(h) : h \in H\}$ be an isonormal Gaussian process over a separable real Hilbert space $H$. Let $\mathcal{S}$ denote the class of smooth cylindrical random variables of the form $F = f(W(h_1), \dots, W(h_m))$ with $m \ge 1$, $h_1, \dots, h_m \in H$, and $f \in C_p^\infty(\mathbb{R}^m)$ (smooth with all partial derivatives of at most polynomial growth). The **Malliavin derivative** of $F \in \mathcal{S}$ is the $H$-valued random variable

$$
DF := \sum_{i=1}^m \partial_i f\bigl(W(h_1), \dots, W(h_m)\bigr)\, h_i.
$$

Iterating yields the $k$-th derivative $D^k F \in L^p(\Omega; H^{\otimes k})$ for $k \ge 1$ and $p \ge 1$. Because $D^k$ is closable as an operator from $L^p(\Omega)$ to $L^p(\Omega; H^{\otimes k})$, the **Malliavin–Sobolev space** $\mathbb{D}^{k,p}$ is defined as the closure of $\mathcal{S}$ under the norm

$$
\|F\|_{k,p} := \left(\mathbb{E}[|F|^p] + \sum_{j=1}^k \mathbb{E}\bigl[\|D^j F\|_{H^{\otimes j}}^p\bigr]\right)^{1/p}.
$$

For a continuously differentiable $\varphi : \mathbb{R} \to \mathbb{R}$ with $|\varphi'(x)| \le C(1 + |x|^\alpha)$ for some $\alpha \ge 0$, and $F \in \mathbb{D}^{1,p}$ with $p \ge \alpha + 1$, the chain rule holds: $\varphi(F) \in \mathbb{D}^{1, p/(\alpha + 1)}$ and $D(\varphi(F)) = \varphi'(F)\, DF$.

## Depends on

- [Isonormal Gaussian process and Wiener–Itô chaos decomposition](isonormal-gaussian-process-and-wiener-chaos.md)

## Proof depends on

- [Isonormal Gaussian process and Wiener–Itô chaos decomposition](isonormal-gaussian-process-and-wiener-chaos.md)

## Sources

- D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Probability and Its Applications, Springer (2006), [Springer](https://link.springer.com/book/10.1007/3-540-28329-3), Chapter 1, Section 1.2, Definition 1.2.1, Proposition 1.2.1, and Proposition 1.2.3.
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <https://nualart.ku.edu/Course.pdf>, Sections 5.1–5.2, Definition 5.1, Proposition 5.3 and Proposition 5.4 (with $\alpha = 0$ for the chain rule).
