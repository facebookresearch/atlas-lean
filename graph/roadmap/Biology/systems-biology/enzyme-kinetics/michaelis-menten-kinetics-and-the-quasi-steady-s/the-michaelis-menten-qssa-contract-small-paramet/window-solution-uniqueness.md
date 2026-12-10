# Window solutions of the Michaelis–Menten system are unique

Two solutions of the Michaelis–Menten system on a time window $[0, t_1]$, $t_1 \ge 0$, with the same total enzyme and the same initial substrate and complex agree on the whole window.

For real $k_1, k_b, k_2, e_0$ and $t_1 \ge 0$, let $(s, c)$ and $(\tilde s, \tilde c)$ both be
[solutions of the Michaelis–Menten system on the window](is-solution-on.md) $[0, t_1]$ with total
enzyme $e_0$: at every $t \in [0, t_1]$ both pairs have two-sided derivatives with

$$s' = -k_1 (e_0 - c)\, s + k_b c, \qquad c' = k_1 (e_0 - c)\, s - (k_b + k_2)\, c,$$

and likewise for $(\tilde s, \tilde c)$. If $s(0) = \tilde s(0)$ and $c(0) = \tilde c(0)$, then
$s(t) = \tilde s(t)$ and $c(t) = \tilde c(t)$ for every $t \in [0, t_1]$. No sign condition on the
rate constants or the data is needed.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Theorem 2.2 (Picard–Lindelöf) and the
  opening uniqueness argument of Section 2.6, pp. 38 and 50–51 in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
- Model background: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state approximation
  of the Michaelis–Menten reaction mechanism at low enzyme concentrations", *Nonlinear Analysis: Real World Applications* 78 (2024), 104088, <https://doi.org/10.1016/j.nonrwa.2024.104088>; locators from the version read, arXiv:2305.12602v2 (2024),
  Section 1, Eq. (1) (the system in the variables $s, c$ with $e = e_0 - c$ and data $s(0) = s_0$,
  $c(0) = 0$), <https://arxiv.org/abs/2305.12602v2>.
