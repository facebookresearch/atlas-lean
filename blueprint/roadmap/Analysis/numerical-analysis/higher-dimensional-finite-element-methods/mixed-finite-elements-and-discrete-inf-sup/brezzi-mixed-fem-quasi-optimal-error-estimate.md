# Brezzi quasi-optimal a priori error estimate for mixed finite elements

When a conforming mixed finite-element pair satisfies both discrete kernel ellipticity and the discrete LBB inf-sup condition uniformly in $h$, the discrete saddle-point solution is unique and achieves quasi-optimal convergence in both variables.

Let $(V, Q)$ be real Hilbert spaces with bounded bilinear forms $a : V \times V \to \mathbb{R}$ (norm $\|a\|$) and $b : V \times Q \to \mathbb{R}$ (norm $\|b\|$, associated bounded linear operator $B : V \to Q'$ defined by $\langle B v, q \rangle = b(v, q)$), and let $(u, p) \in V \times Q$ solve the continuous saddle-point problem $a(u, v) + b(v, p) = \langle f, v \rangle$, $b(u, q) = \langle g, q \rangle$. Let $V_h \subset V$ and $Q_h \subset Q$ be closed subspaces, and set $K_h = \{v_h \in V_h : b(v_h, q_h) = 0 \text{ for all } q_h \in Q_h\}$. Assume:

1. (**Discrete kernel coercivity**) there exists $\alpha_h > 0$ such that $a(v_h, v_h) \ge \alpha_h \|v_h\|_V^2$ for all $v_h \in K_h$ (more generally, the discrete kernel inf-sup condition with constant $\alpha_h > 0$);
2. (**Discrete LBB inf-sup**) $b$ satisfies the discrete inf-sup condition on $V_h \times Q_h$ with constant $\beta_h > 0$.

Then the discrete saddle-point problem has a unique solution $(u_h, p_h) \in V_h \times Q_h$, and

$$
\|u - u_h\|_V \le \Bigl( 1 + \frac{\|a\|}{\alpha_h} \Bigr) \Bigl( 1 + \frac{\|b\|}{\beta_h} \Bigr) \inf_{v_h \in V_h} \|u - v_h\|_V + \frac{\|b\|}{\alpha_h} \inf_{q_h \in Q_h} \|p - q_h\|_Q,
$$

$$
\|p - p_h\|_Q \le \frac{\|a\|}{\beta_h} \|u - u_h\|_V + \Bigl( 1 + \frac{\|b\|}{\beta_h} \Bigr) \inf_{q_h \in Q_h} \|p - q_h\|_Q.
$$

If $K_h \subset K = \ker B$ (exact discrete divergence-freeness, as for Raviart–Thomas–$\mathcal{P}_k^{\mathrm{disc}}$ mixed Poisson), the pressure-approximation term decouples from the $u$-error bound.

## Depends on

- [Babuška–Brezzi theorem for saddle-point problems](../../banach-ne-as-babu-ka-theorem/babuska-brezzi-theorem-for-saddle-point-problems.md)
- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)

## Proof depends on

- [Babuška–Brezzi theorem for saddle-point problems](../../banach-ne-as-babu-ka-theorem/babuska-brezzi-theorem-for-saddle-point-problems.md)
- [Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion](discrete-lbb-inf-sup-and-fortin-criterion.md)
- [Galerkin orthogonality](../../c-a-s-lemma/galerkin-orthogonality.md)

## Sources

- [F. Brezzi, On the existence, uniqueness and approximation of saddle-point problems arising from Lagrangian multipliers, *RAIRO Anal. Numér.* 8 (1974), 129–151](https://doi.org/10.1051/m2an/197408R201291), Section 2, Theorem 2.1, pp. 136–139.
- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 5.2.2, Theorem 5.2.2, pp. 278–280.
