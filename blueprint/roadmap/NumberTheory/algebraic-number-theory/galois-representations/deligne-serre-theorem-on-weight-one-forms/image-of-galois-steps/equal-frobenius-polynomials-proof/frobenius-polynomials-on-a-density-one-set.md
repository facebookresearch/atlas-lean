# Equal Frobenius polynomials on a set of density one give equal characteristic polynomials

Let $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ with its Krull topology, let $k$ be $\mathbb{C}$ or a finite field, each with the
discrete topology, or a finite extension of $\mathbb{Q}_\ell$ for a prime $\ell$, and let $\rho, \rho' \colon G \to \mathrm{GL}_n(k)$
be continuous homomorphisms. Let $X$ be a set of primes of Dirichlet density $1$ such that $\rho$ and $\rho'$ are
unramified at every $p \in X$ with $P_{\rho,p}(T) = P_{\rho',p}(T)$, in the notation of
[Lemme 3.2](semisimple-galois-representations-with-equal-frobenius-polynomials.md). Then

$$\det\bigl(1 - \rho(\sigma) T\bigr) = \det\bigl(1 - \rho'(\sigma) T\bigr) \qquad \text{for every } \sigma \in G.$$

If instead $\operatorname{Tr}(F_{\rho,p}) = \operatorname{Tr}(F_{\rho',p})$ for every $p \in X$, then $\operatorname{Tr} \rho(\sigma) = \operatorname{Tr} \rho'(\sigma)$ for every
$\sigma \in G$.

This is the first half of the proof of Lemme 3.2, the part Deligne and Serre attribute to the Chebotarev density
theorem. Serre argues in the same way for $\ell$-adic representations: the Frobenius elements are dense, and the traces
are continuous.

Proof. The map $\sigma \mapsto \det(1 - \rho(\sigma)T) - \det(1 - \rho'(\sigma)T)$ is continuous from $G$ to $k^n$, the space of
coefficients, so its zero set $Z$ is closed, and it suffices to show that $Z$ meets every coset $\sigma U$ of every open
normal subgroup $U$ of $G$. Let $L \subset \overline{\mathbb{Q}}$ be the fixed field of $U$, a finite Galois extension of $\mathbb{Q}$. By the
[Chebotarev density theorem](../../../../adeles-class-field-theory/chebotarev-density-theorem.md) the primes unramified in
$L$ whose Frobenius class in $\operatorname{Gal}(L/\mathbb{Q})$ is that of $\sigma|_L$ have Dirichlet density at least $1/[L : \mathbb{Q}] > 0$,
so one of them, $p$, lies in $X$, whose complement has density $0$. Choose a place $w$ of $\overline{\mathbb{Q}}$ above $p$ whose
restriction to $L$ has Frobenius element $\sigma|_L$, and a Frobenius substitution $\tau \in G$ at $w$. Then $\tau \in \sigma U$, and
since $\rho$ and $\rho'$ are trivial on the inertia group of $w$, $\rho(\tau)$ and $\rho'(\tau)$ are the elements $F_{\rho,p}$ and
$F_{\rho',p}$ for the place $w$; so $\tau \in Z$. The same argument applies to the traces.

## Depends on

- [Frobenius conjugacy class](../../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), for the Frobenius substitutions and the elements $F_{\rho,p}$

## Proof depends on

- [Chebotarev density theorem](../../../../adeles-class-field-theory/chebotarev-density-theorem.md), applied to the finite Galois extensions of $\mathbb{Q}$ cut out by the open normal subgroups of $G$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §3.1, pp. 512–513, for linear representations and
  the elements $F_{\rho,p}$; Lemme 3.2 and its proof, p. 513 ("Cela résulte du théorème de densité de Cebotarev").
- J.-P. Serre, *Abelian ℓ-adic representations and elliptic curves*, W. A. Benjamin, New York (1968); reprinted,
  Addison-Wesley, Redwood City (1989): chap. I, §2.2, Corollary 2 (a) to Čebotarev's density theorem, p. I-8 ("The
  Frobenius elements of the unramified places of L are dense in Gal(L/K)"), and the proof of the Theorem of §2.3,
  p. I-11, for traces of ℓ-adic representations; his density there is the natural density of p. I-7, not the Dirichlet
  density used here; not read for this page.
