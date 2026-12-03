# Eigenforms are cuspidal or Eisenstein

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ and $k \ge 1$ an integer with $\varepsilon(-1) = (-1)^k$, and
let $f \ne 0$ be a [modular form of type $(k, \varepsilon)$ on $\Gamma_0(N)$](../modular-forms-of-type-k-epsilon.md) that is an eigenvector of the
Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Then at least one of the following holds:

1. some nonzero cusp form of type $(k, \varepsilon)$ on $\Gamma_0(N)$ that is an eigenvector of the $T_p$, $p \nmid N$, has
   the eigenvalues $a_p$;
2. there are Dirichlet characters $\psi$ and $\psi'$, with $\psi\psi' = \varepsilon$ as characters mod $N$, such that
   $a_p = \psi(p) + \psi'(p)\, p^{k-1}$ for every prime $p \nmid N$.

The space of forms of type $(k, \varepsilon)$ is the direct sum of the cusp forms and the space spanned by Eisenstein
series, both stable under the $T_p$, $p \nmid N$; the components of $f$ are eigenvectors with the eigenvalues $a_p$, and
when its cuspidal component vanishes, $f$ has the eigenvalues of one of the Eisenstein series of a $T_p$-eigenbasis,
whose eigenvalues are $\psi(p) + \psi'(p)\, p^{k-1}$ by Hecke's results ([9], p. 690, which Deligne and Serre cite for
this case in their Remarque 6.2).

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../modular-forms-of-type-k-epsilon.md), for forms of type $(k, \varepsilon)$, cusp forms and the operators $T_p$

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the decomposition of §1.9 of Deligne–Serre of the forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$ into cusp forms and
  the space of Eisenstein series, and its stability under the $T_p$, $p \nmid N$;
- a basis of the Eisenstein space of eigenvectors of the $T_p$, $p \nmid N$, indexed by pairs of characters $\psi$, $\psi'$
  with $\psi\psi' = \varepsilon$ and divisors of the level, with eigenvalues $\psi(p) + \psi'(p)\, p^{k-1}$ (Hecke, as cited
  in Deligne–Serre (1974), p. 521);
- the linear independence of eigenvectors with distinct systems of eigenvalues, which gives the dichotomy.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.9, p. 510, for the decomposition; Remarque 6.2, p. 521, for the
  Eisenstein series, from Hecke's results.
- E. Hecke, *Mathematische Werke*, p. 690, as cited in Deligne–Serre (1974), p. 521; not read.
- W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics 79, AMS (2007), author's copy
  <https://wstein.org/books/modform/stein-modform.pdf>: §5.1, p. 83, for the decomposition
  $M_k(N, \varepsilon) = E_k(N, \varepsilon) \oplus S_k(N, \varepsilon)$ as modules over the Hecke algebra, for every $k$;
  §5.3, Theorems 5.8–5.10, p. 88 (from Miyake, *Modular Forms*, Ch. 7), for the basis of $E_k(N, \varepsilon)$ of the
  series $E_{k,\chi,\psi}(q^t)$ with $\chi\psi = \varepsilon$, which are eigenforms with $T_p$-eigenvalue
  $\chi(p) + \psi(p)\, p^{k-1}$ (the coefficient of $q^p$), and for $k = 2$, $\varepsilon = 1$ the forms
  $E_2(q) - t E_2(q^t)$, with eigenvalue $1 + p$.
