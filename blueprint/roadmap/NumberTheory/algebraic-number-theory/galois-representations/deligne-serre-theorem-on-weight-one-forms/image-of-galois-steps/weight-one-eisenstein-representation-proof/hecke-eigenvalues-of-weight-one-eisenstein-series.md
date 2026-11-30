# Hecke eigenvalues of the weight-one Eisenstein series

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ with $\varepsilon(-1) = -1$, and let $f \ne 0$ be an Eisenstein
series of [type $(1, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md), a form whose
decomposition in §1.9 of Deligne–Serre has no cuspidal part, that is an eigenvector of the Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Then there are characters $\chi_1$,
$\chi_2$ of $(\mathbb{Z}/N\mathbb{Z})^*$ such that

$$\chi_1 \chi_2 = \varepsilon \qquad \text{and} \qquad a_p = \chi_1(p) + \chi_2(p) \quad \text{for every prime } p \nmid N.$$

Deligne and Serre take this from Hecke in §8.1, where it gives the case of Théorème 4.1 for an Eisenstein series.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for forms of type $(1, \varepsilon)$ and the operators $T_p$

## Expansion

This node is still to be broken down. A good expansion states and links:

- the Eisenstein series of weight $1$ attached to pairs of Dirichlet characters $(\chi, \psi)$ with $\chi\psi = \varepsilon$, with their
  $q$-expansions, and the forms obtained from them by $z \mapsto tz$, as modular forms of type $(1, \varepsilon)$ on
  $\Gamma_0(N)$;
- the theorem that these forms span the Eisenstein series of type $(1, \varepsilon)$ on $\Gamma_0(N)$, and that each is an
  eigenvector of the $T_p$, $p \nmid N$, with eigenvalue $\chi(p) + \psi(p)$ (Hecke [9], p. 690, as cited in Deligne–Serre
  (1974), p. 525; not read);
- the linear algebra that gives the eigenvalues $a_p$ of $f$: a basis of eigenvectors may be taken among these forms, and
  every one of them with a nonzero coefficient in $f$ has the eigenvalues of $f$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.1, p. 525 ("Si f est une série d'Eisenstein, il
  existe des caractères $\chi_1$ et $\chi_2$ de $(\mathbf{Z}/N\mathbf{Z})^*$ tels que $\chi_1 . \chi_2 = \varepsilon$ et que
  $a_p = \chi_1(p) + \chi_2(p)$ pour $p \nmid N$ (cf. [9], p. 690)"); §1.9, p. 510, for Eisenstein series.
- E. Hecke, *Mathematische Werke*, 2nd ed., Vandenhoeck und Ruprecht, Göttingen (1970), p. 690, as cited in
  Deligne–Serre (1974), p. 525; not read.
