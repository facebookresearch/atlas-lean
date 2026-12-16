# Closed formula for genus-$0$ $\psi$-class intersection numbers

For every $n \ge 3$ and every tuple of non-negative integers $(d_1, \dots, d_n)$ with $\sum_{i=1}^n d_i = n - 3$, the genus-$0$ descendant intersection number equals the multinomial coefficient $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_0 = \frac{(n - 3)!}{d_1! \cdots d_n!}$, proved directly from the string equation and $\langle \tau_0^3 \rangle_0 = 1$.

**Theorem.** Let $n \ge 3$ and $d_1, \dots, d_n \in \mathbb{Z}_{\ge 0}$ satisfy $d_1 + \dots + d_n = n - 3$. Then

$$\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_0 = \int_{\overline{\mathcal{M}}_{0,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} = \frac{(n - 3)!}{d_1! \cdots d_n!}.$$

**Proof by induction on $n \ge 3$.** For $n = 3$, the condition $d_1 + d_2 + d_3 = 0$ forces $(d_1, d_2, d_3) = (0, 0, 0)$, and $\langle \tau_0^3 \rangle_0 = 1 = \frac{0!}{0!\,0!\,0!}$. For $n \ge 4$, the sum $\sum_{i=1}^n d_i = n - 3 < n$ implies that at least three entries equal $0$. By symmetry, reorder so that $d_n = 0$. Since $2 \cdot 0 - 2 + (n - 1) = n - 3 > 0$, the string equation applies and gives

$$\langle \tau_{d_1} \cdots \tau_{d_{n-1}} \tau_0 \rangle_0 = \sum_{\substack{1 \le i \le n-1 \\ d_i > 0}} \langle \tau_{d_1} \cdots \tau_{d_i - 1} \cdots \tau_{d_{n-1}} \rangle_0.$$

By the inductive hypothesis at $n - 1$ (where the shifted tuple sums to $n - 4$),

$$\langle \tau_{d_1} \cdots \tau_{d_{n-1}} \tau_0 \rangle_0 = \sum_{\substack{1 \le i \le n-1 \\ d_i > 0}} \frac{(n - 4)!}{d_1! \cdots (d_i - 1)! \cdots d_{n-1}!} = \frac{(n - 4)!}{d_1! \cdots d_{n-1}!} \sum_{i=1}^{n-1} d_i = \frac{(n - 4)!(n - 3)}{d_1! \cdots d_{n-1}!\, 0!} = \frac{(n - 3)!}{d_1! \cdots d_n!}.$$

**Worked checks for $n = 4$ and $n = 5$:**

- $n = 4$ ($\sum d_i = 1$): the unique partition up to permutation is $(1, 0, 0, 0)$, giving $\langle \tau_1 \tau_0^3 \rangle_0 = \langle \tau_0^3 \rangle_0 = 1 = \frac{1!}{1!\,(0!)^3}$;
- $n = 5$ ($\sum d_i = 2$): there are two partitions up to permutation:
  - $(2, 0, 0, 0, 0)$: $\langle \tau_2 \tau_0^4 \rangle_0 = \langle \tau_1 \tau_0^3 \rangle_0 = 1 = \frac{2!}{2!\,(0!)^4}$;
  - $(1, 1, 0, 0, 0)$: $\langle \tau_1^2 \tau_0^3 \rangle_0 = \langle \tau_0 \tau_1 \tau_0^2 \rangle_0 + \langle \tau_1 \tau_0 \tau_0^2 \rangle_0 = 1 + 1 = 2 = \frac{2!}{1!\,1!\,(0!)^3}$.

## Depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)

## Proof depends on

- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](descendant-intersection-numbers.md)
- [The string equation for $\psi$-class intersection numbers](../tautological-ring/string-equation-for-psi-classes.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.28), pp. 251–252, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, in *Handbook of Teichmüller Theory, Volume III*, EMS, 2012, §2.2, Proposition 2.4, pp. 685–686, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
