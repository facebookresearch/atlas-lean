# Congruent forms modulo λ have the same eigenvalues modulo λ

Let $K' \subset \mathbb{C}$ be a number field and $\lambda'$ a finite place of $K'$, with valuation ring
$\mathcal{O}_{\lambda'}$, maximal ideal $\mathfrak{m}_{\lambda'}$ and residue field $k_{\lambda'}$, and let $N \ge 1$.
Let $f = \sum_n c_n q^n$ and $f' = \sum_n c'_n q^n$ be [modular forms](../modular-forms-of-type-k-epsilon.md) of types
$(k, \varepsilon)$ and $(k', \varepsilon')$ on $\Gamma_0(N)$ whose coefficients lie in $\mathcal{O}_{\lambda'}$, with $f
\equiv f' \pmod{\lambda'}$: $c_n - c'_n \in \mathfrak{m}_{\lambda'}$ for every $n$. Then $f \not\equiv 0$ if and only if
$f' \not\equiv 0 \pmod{\lambda'}$. Let $p \nmid N$ be a prime such that $\varepsilon(p)p^{k-1}$ and
$\varepsilon'(p)p^{k'-1}$ lie in $\mathcal{O}_{\lambda'}$ and

$$\varepsilon(p)\, p^{k-1} \equiv \varepsilon'(p)\, p^{k'-1} \pmod{\lambda'}.$$

If $f$ is an eigenvector of $T_p$ modulo $\lambda'$ with eigenvalue $a_p \in k_{\lambda'}$, that is, the reduction
modulo $\mathfrak{m}_{\lambda'}$ of the $q$-expansion of $f|T_p$ is $a_p$ times that of $f$, then so is $f'$, with the
same eigenvalue $a_p$.

Proof. By formula (1.6.1), the coefficient of $q^n$ in $f|T_p$ is $c_{pn} + \varepsilon(p)p^{k-1} c_{n/p}$, with
$c_{n/p} = 0$ when $p \nmid n$, and likewise for $f'$. These agree modulo $\mathfrak{m}_{\lambda'}$, so $f'|T_p \equiv
f|T_p \equiv a_p f \equiv a_p f' \pmod{\lambda'}$.

This is the last clause of §6.8 of Deligne–Serre: the congruence on $\varepsilon(p)p^{k-1}$ "entraîne la première pourvu
que $f \equiv f'$ (mod $\lambda'$)", the first condition being $a_p \equiv a'_p$ (mod $\lambda'$).

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../modular-forms-of-type-k-epsilon.md), for forms of type $(k, \varepsilon)$ and the operators $T_p$

## Proof depends on

This node has no prerequisites.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.6 and (6.6.1), p. 521, for λ-integral forms and
  eigenvectors modulo λ; §6.8, p. 522; (1.6.1), p. 509, for the action of $T_p$ on $q$-expansions.
