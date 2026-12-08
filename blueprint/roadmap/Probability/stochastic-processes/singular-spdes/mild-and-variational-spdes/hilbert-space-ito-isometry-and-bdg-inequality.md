# Hilbert-space stochastic integral, Itô isometry, and Burkholder–Davis–Gundy inequality

For predictable operator-valued integrands taking values in the Hilbert–Schmidt space $L_2(U_0, H)$, the infinite-dimensional Itô integral is a continuous $H$-valued square-integrable martingale satisfying an exact Itô isometry and Burkholder–Davis–Gundy maximal bounds.

Let $U$ and $H$ be separable real Hilbert spaces, let $(W_t)_{t \in [0, T]}$ be a $Q$-Wiener or cylindrical Wiener process with reproducing kernel Hilbert space $U_0 = Q^{1/2}(U)$, and let $L_2(U_0, H)$ be the Hilbert space of Hilbert–Schmidt operators $\Phi : U_0 \to H$ with norm $\|\Phi\|_{L_2(U_0, H)}^2 := \sum_{k=1}^\infty \|\Phi e_k\|_H^2$ for an orthonormal basis $(e_k)$ of $U_0$.

**Theorem (Hilbert-space Itô isometry and BDG inequality).** Let $\Phi : [0, T] \times \Omega \to L_2(U_0, H)$ be predictable with $\mathbb{E}\bigl[\int_0^T \|\Phi(s)\|_{L_2(U_0, H)}^2\,ds\bigr] < \infty$. Then the stochastic integral $M_t := \int_0^t \Phi(s)\,dW_s$ is uniquely defined as a continuous $H$-valued square-integrable $(\mathcal{F}_t)$-martingale (independent of the Hilbert–Schmidt enlargement $U_1$ when $W$ is cylindrical), and satisfies:

1. *(Itô isometry.)* For every $t \in [0, T]$,

$$
\mathbb{E}\!\left[\left\|\int_0^t \Phi(s)\, dW_s\right\|_H^2\right] = \mathbb{E}\!\left[\int_0^t \|\Phi(s)\|_{L_2(U_0, H)}^2\, ds\right].
$$

2. *(Burkholder–Davis–Gundy inequality.)* For every $p \in (0, \infty)$, there exist universal constants $0 < c_p \le C_p < \infty$ (independent of $U, H, \Phi, T$) such that

$$
c_p\, \mathbb{E}\!\left[\left(\int_0^T \|\Phi(s)\|_{L_2(U_0, H)}^2\, ds\right)^{p/2}\right] \le \mathbb{E}\!\left[\sup_{0 \le t \le T} \left\|\int_0^t \Phi(s)\, dW_s\right\|_H^p\right] \le C_p\, \mathbb{E}\!\left[\left(\int_0^T \|\Phi(s)\|_{L_2(U_0, H)}^2\, ds\right)^{p/2}\right].
$$

## Depends on

- [Q-Wiener processes and cylindrical Wiener processes on a Hilbert space](q-wiener-and-cylindrical-wiener-processes.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Hilbert–Schmidt matrix](../../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md)

## Proof depends on

- [Q-Wiener processes and cylindrical Wiener processes on a Hilbert space](q-wiener-and-cylindrical-wiener-processes.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Hilbert–Schmidt matrix](../../../../Analysis/operator-theory/compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md)

## Sources

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge University Press (2014), Chapter 4, Sections 4.2–4.3 and Theorem 4.36, [Cambridge](https://doi.org/10.1017/CBO9781107295513).
- W. Liu and M. Röckner, *Stochastic Partial Differential Equations: An Introduction*, Springer (2015), Chapter 2, Proposition 2.3.5 and Appendix D, [Springer](https://doi.org/10.1007/978-3-319-22354-4).
