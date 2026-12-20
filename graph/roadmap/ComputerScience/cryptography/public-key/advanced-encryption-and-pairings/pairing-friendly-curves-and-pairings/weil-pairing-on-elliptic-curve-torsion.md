# Weil pairing on elliptic curve torsion points

For an elliptic curve $E/k$ and an integer $m \ge 1$ coprime to $\operatorname{char}(k)$, the Weil pairing $e_m : E[m] \times E[m] \to \mu_m(\bar{k})$ maps pairs of $m$-torsion points to $m$-th roots of unity via ratios of Miller rational functions.

Let $k$ be a field with algebraic closure $\bar{k}$, let $E/k$ be an elliptic curve, and let $m \ge 1$ be an integer not divisible by $\operatorname{char}(k)$. Let $E[m] = \{P \in E(\bar{k}) : [m]P = O\} \cong (\mathbb{Z}/m\mathbb{Z})^2$ and let $\mu_m(\bar{k}) = \{\zeta \in \bar{k}^\times : \zeta^m = 1\}$.

For any $P, Q \in E[m]$, choose degree-zero divisors $D_P, D_Q \in \operatorname{Div}^0(E)$ with disjoint supports such that $D_P \sim (P) - (O)$ and $D_Q \sim (Q) - (O)$. Since $m D_P$ and $m D_Q$ are principal, there exist rational functions $f_P, f_Q \in \bar{k}(E)^\times$ with $\operatorname{div}(f_P) = m D_P$ and $\operatorname{div}(f_Q) = m D_Q$. The **Weil pairing** is defined by

$$
e_m(P, Q) = \frac{f_P(D_Q)}{f_Q(D_P)} \in \mu_m(\bar{k}),
$$

where for a divisor $D = \sum_R n_R (R)$ disjoint from $\operatorname{div}(f)$ one writes $f(D) = \prod_R f(R)^{n_R}$. By Weil reciprocity, this value is independent of the choices of $D_P, D_Q, f_P, f_Q$ and can be evaluated in $O(\log m)$ field operations via two invocations of Miller's algorithm (with a single random shift point $R$ to ensure disjoint supports when $P \neq Q$).

## Depends on

- [Miller's algorithm](../pairing-computation/millers-algorithm.md)
- [Bilinear groups](../bilinear-groups.md)

## Proof depends on

None.

## Sources

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106, Springer, 2009, [doi:10.1007/978-0-387-09494-6](https://doi.org/10.1007/978-0-387-09494-6), Chapter III, Section 8.
- V. S. Miller, "The Weil pairing, and its efficient calculation", *Journal of Cryptology* **17** (2004), 235–261, [doi:10.1007/s00145-004-0315-8](https://doi.org/10.1007/s00145-004-0315-8), Section 2.
