# Hecke eigenforms and newforms for Γ₁(N)

This node is still to be broken down. It covers the cusp forms that Galois representations are attached
to. For integers $N \ge 1$ and $k$, let $S_k(\Gamma_1(N))$ be the space of [cusp forms](modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $k$
for [$\Gamma_1(N)$](modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md), with $q$-expansions $f = \sum_{n \ge 1} a_n(f) q^n$, $q = e^{2\pi i \tau}$, and with its Hecke
operators $T_n$ ($n \ge 1$) and diamond operators $\langle d \rangle$ ($d \in (\mathbb{Z}/N\mathbb{Z})^\times$),
which commute. For a Dirichlet character $\varepsilon$ modulo $N$, $S_k(N, \varepsilon)$ is the subspace on which
each $\langle d \rangle$ acts as $\varepsilon(d)$.

- A **cuspidal eigenform** for the Hecke operators away from the level is a nonzero $f \in S_k(\Gamma_1(N))$ that
  is an eigenvector of $T_\ell$ for every prime $\ell \nmid N$; its eigenvalues $a_\ell$, $T_\ell f = a_\ell f$,
  are its Hecke eigenvalues.
- For a positive divisor $M$ of $N$ and a positive divisor $t$ of $N/M$, the degeneracy map
  $\alpha_t \colon S_k(\Gamma_1(M)) \to S_k(\Gamma_1(N))$ sends $f(q)$ to $f(q^t)$, and $\beta_t$ is the map in the
  other direction, from $S_k(\Gamma_1(N))$ to $S_k(\Gamma_1(M))$, of Lang's *Introduction to modular forms*,
  Chapter VIII. The **old subspace** $S_k(\Gamma_1(N))^{\mathrm{old}}$ is the sum of the images of the maps $\alpha_t$
  with $M$ a proper divisor of $N$, and the **new subspace** $S_k(\Gamma_1(N))^{\mathrm{new}}$ is the intersection of
  the kernels of the maps $\beta_t$ with $M$ a proper divisor of $N$. Then
  $S_k(\Gamma_1(N)) = S_k(\Gamma_1(N))^{\mathrm{new}} \oplus S_k(\Gamma_1(N))^{\mathrm{old}}$, and both subspaces are
  preserved by all the Hecke operators.
- A **newform** of weight $k$ and level $N$ is an $f \in S_k(\Gamma_1(N))^{\mathrm{new}}$ that is an eigenvector of
  every $T_n$ and normalized by $a_1(f) = 1$. Then $T_n f = a_n(f) f$ for every $n$; $f$ lies in
  $S_k(N, \varepsilon)$ for a Dirichlet character $\varepsilon$ modulo $N$, unique since $\langle d \rangle f = \varepsilon(d) f$,
  its nebentypus; and the field $\mathbb{Q}(a_n(f) : n \ge 1) \subset \mathbb{C}$ is a number field.

A good expansion has pages for: the $q$-expansions of the [cusp forms](modular-curves-and-hecke-operators-of-level-n/cusp-form.md) for $\Gamma_1(N)$; the
Hecke operators $T_n$ and $\langle d \rangle$ on them in every weight $k$, as double coset operators for the
weight-$k$ action, extending the [Hecke operators $T_n$ on weight-two cusp forms for a group of level
$N$](modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md) to every weight, and their commutativity; the decomposition by nebentypus; the Petersson inner product on cusp forms and the adjointness
of the Hecke operators prime to the level; the degeneracy maps and the old and new subspaces; and the theorem
of Atkin, Lehner and Li that the newforms form a basis of the new subspace, are determined by their Hecke
eigenvalues at almost all primes, and that every eigenvalue system away from the level of a cuspidal
eigenform is that of a newform of a level dividing $N$.

## Depends on

- [Cusp form](modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_k(\Gamma_1(N))$
- [Congruence subgroup $\Gamma_1(N)$](modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Hecke operator](hecke-operators/hecke-operator.md), for the Hecke operators as double coset operators

## Proof depends on

Its proof uses the inputs listed in the expansion note.

## Sources

- F. Diamond and J. Im, "Modular forms and modular curves", Canadian Mathematical Society Conference Proceedings
  17 (1995): §6.1, where the new subspace is defined as the orthogonal complement of the old subspace for the
  Petersson inner product, and §6.3 ("A normalized eigenform in $S_k(\Gamma_1(N))^{\mathrm{new}}$ is called a newform
  (or a primitive cusp form) of level $N$").
- W. Stein, *Modular Forms: A Computational Approach*, Graduate Studies in Mathematics 79, American
  Mathematical Society (2007), author's version <https://wstein.org/books/modform/stein-modform.pdf>: §9.2,
  p. 161 ((9.2.1), the degeneracy maps $\alpha_t \colon f(q) \mapsto f(q^t)$; "There are also maps $\beta_t$ in the other
  direction; see [Lan95, Ch. VIII]") and p. 162 ("The old subspace of $S_k(\Gamma_1(N))$ … is the sum of the images of
  all maps $\alpha_t$ with $M$ a proper divisor of $N$ and $t$ any divisor of $N/M$ … The new subspace of
  $S_k(\Gamma_1(N))$ … is the intersection of the kernel of all maps $\beta_t$ with $M$ a proper divisor of $N$. One can
  use the Petersson inner product to show that $S_k(\Gamma_1(N)) = S_k(\Gamma_1(N))^{\mathrm{new}} \oplus
  S_k(\Gamma_1(N))^{\mathrm{old}}$. Moreover, the new and old subspaces are preserved by all Hecke operators");
  Definition 9.9, p. 164 ("A newform is a $\mathbb{T}$-eigenform $f \in S_k(\Gamma_1(N))^{\mathrm{new}}$
  that is normalized so that the coefficient of $q$ is $1$") and Proposition 9.10 ($T_n f = a_n f$ for a
  normalized eigenvector of all $T_n$ in $M_k(N, \varepsilon)$); Remark 9.11, p. 164 (the diamond operators lie in
  the Hecke algebra, "Thus any $\mathbb{T}$-eigenform in $M_k(\Gamma_1(N))$ lies in a subspace $M_k(N, \varepsilon)$ for some
  Dirichlet character $\varepsilon$").
- K. Kato, "p-adic Hodge theory and values of zeta functions of modular forms", Astérisque 295 (2004),
  117–290, <https://www.numdam.org/item/AST_2004__295__117_0.pdf>: §6.3, p. 161 (for a normalized newform $f$,
  "$F = \mathbb{Q}(a_n ; n \ge 1) \subset \mathbb{C}$. Then $F$ is a finite extension of $\mathbb{Q}$"), where §6 fixes
  $k \geq 2$ (p. 160).
- P. Deligne and J.-P. Serre, "Formes modulaires de poids 1", Ann. Sci. École Norm. Sup. (4) 7 (1974),
  507–530, <http://www.numdam.org/item?id=ASENS_1974_4_7_4_507_0>: Théorème 4.1, pp. 513–514, and Théorème 4.6 (b), p. 514, for weight $1$:
  for a newform $f$ of weight $1$ ("parabolique primitive", §1.7) with nebentypus $\varepsilon$, which is odd as
  $f \ne 0$, the series $\sum_{n \geq 1} a_n n^{-s}$ is the Artin $L$-function $L(s, \rho)$ of a continuous
  representation $\rho \colon \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\mathbb{C})$, whose image is finite
  (Remarque 3.4), so that all the $a_n$ lie in one cyclotomic field.
