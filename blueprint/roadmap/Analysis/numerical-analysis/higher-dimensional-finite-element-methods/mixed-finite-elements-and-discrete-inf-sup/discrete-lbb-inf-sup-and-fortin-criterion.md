# Discrete Ladyzhenskaya–Babuška–Brezzi inf-sup stability and Fortin's criterion

A conforming mixed finite-element pair $(V_h, Q_h)$ inherits the continuous inf-sup condition uniformly in $h$ if and only if there exists a uniformly bounded linear Fortin operator preserving the discrete constraint pairing.

Let $V$ and $Q$ be real Hilbert spaces, let $b : V \times Q \to \mathbb{R}$ be a bounded bilinear form with norm $\|b\|$ satisfying the continuous Ladyzhenskaya–Babuška–Brezzi (LBB) inf-sup condition with constant $\beta > 0$:

$$
\inf_{q \in Q \setminus \{0\}} \sup_{v \in V \setminus \{0\}} \frac{b(v, q)}{\|v\|_V \|q\|_Q} \ge \beta.
$$

Let $V_h \subset V$ and $Q_h \subset Q$ be closed subspaces. Consider the discrete LBB inf-sup condition

$$
\inf_{q_h \in Q_h \setminus \{0\}} \sup_{v_h \in V_h \setminus \{0\}} \frac{b(v_h, q_h)}{\|v_h\|_V \|q_h\|_Q} \ge \beta_h > 0
$$

and the existence of a bounded linear Fortin operator $\Pi_h : V \to V_h$ satisfying $b(\Pi_h v, q_h) = b(v, q_h)$ for all $v \in V, q_h \in Q_h$ with $\|\Pi_h\|_{\mathcal{L}(V, V_h)} \le C_F$. Then:

1. (**Sufficiency**) if such a Fortin operator exists with norm bound $C_F > 0$, then the discrete LBB inf-sup condition holds with $\beta_h \ge \beta / C_F$;
2. (**Necessity**) conversely, if the discrete LBB inf-sup condition holds with constant $\beta_h > 0$, then there exists a linear Fortin operator $\Pi_h : V \to V_h$ with $\|\Pi_h\|_{\mathcal{L}(V, V_h)} \le \|b\| / \beta_h$.

Note that conforming subspaces $V_h \subset V$ and $Q_h \subset Q$ do not automatically inherit the continuous inf-sup condition. For mixed Poisson in $H(\operatorname{div}; \Omega)$ (where the canonical Raviart–Thomas interpolant is not directly bounded on all of $H(\operatorname{div}; \Omega)$), a mesh-independent Fortin operator is built by combining the Raviart–Thomas interpolant with $H^1$-regular elliptic lifting $-\Delta \varphi = \operatorname{div} v$ on convex domains, or via a bounded commuting projection.

## Depends on

- [Babuška–Brezzi theorem for saddle-point problems](../../banach-ne-as-babu-ka-theorem/babuska-brezzi-theorem-for-saddle-point-problems.md)
- [Banach–Nečas–Babuška theorem](../../banach-ne-as-babu-ka-theorem/continuous-linear-equiv-of-bilinear-form.md)

## Proof depends on

- [Babuška–Brezzi theorem for saddle-point problems](../../banach-ne-as-babu-ka-theorem/babuska-brezzi-theorem-for-saddle-point-problems.md)
- [Banach–Nečas–Babuška theorem](../../banach-ne-as-babu-ka-theorem/continuous-linear-equiv-of-bilinear-form.md)

## Sources

- [M. Fortin, An analysis of the convergence of mixed finite element methods, *RAIRO Anal. Numér.* 11 (1977), 341–354](https://doi.org/10.1051/m2an/1977110403411), No. 4, Lemma 4.1 and Proposition 4.1, pp. 346–349 (the sufficiency direction; the necessity direction is from Boffi, Brezzi and Fortin below).
- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 5.4.3, Proposition 5.4.3, pp. 296–298.
