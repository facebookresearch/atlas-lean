# Galois representation of a weight-one cuspidal eigenform

Let $N \ge 1$, let $\varepsilon$ be a Dirichlet character mod $N$ with $\varepsilon(-1) = -1$, and let $f \ne 0$ be a cusp
form of [type $(1, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) that is an eigenvector of the
Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a_p$. Then:

1. there is an integer $A \ge 1$ such that for every prime $p \nmid N$

    $$1 - a_p T + \varepsilon(p) T^2 = (1 - \alpha T)(1 - \beta T)$$

    for roots of unity $\alpha$, $\beta$ of order at most $A$; in particular $a_p$ is a sum of two roots of unity;
2. there is a representation $\rho \colon G \to \mathrm{GL}_2(\mathbb{C})$, $G = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$,
   continuous for the discrete topology of $\mathbb{C}$, hence with finite image, unramified outside $N$, such that

    $$\det(1 - F_{\rho,p} T) = 1 - a_p T + \varepsilon(p) T^2 \qquad \text{for every prime } p \nmid N,$$

    that is, $\operatorname{Tr}(F_{\rho,p}) = a_p$ and $\det(F_{\rho,p}) = \varepsilon(p)$, with unramified and $F_{\rho,p}$ as on
    [Semisimple Galois representations with the same Frobenius polynomials](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md).

This is the cuspidal case of Théorème 4.1 of Deligne–Serre without its irreducibility clause, which is
[Irreducibility of the Galois representation of a weight-one cusp form](../irreducibility-in-weight-one-proof/irreducibility-of-the-galois-representation-of-a-weight-one-cusp-form.md);
part 1 is shown in §8.5 and part 2 in §8.6.

Their proof, in the notation of
[the representations modulo ℓ](../../representations-mod-l-of-a-weight-one-cuspidal-eigenform.md), with $A$, the enlarged field
$K$ and the finite set $Y$ of [the Hecke polynomials modulo λ_ℓ](hecke-polynomials-modulo-lambda.md).
Two facts about the ring of integers $\mathcal{O}_K$ are used, and they are separate. First, the set $L$ is infinite:
by the [Chebotarev density theorem](../../../../adeles-class-field-theory/chebotarev-density-theorem.md), applied to the Galois
extension $K$ of $\mathbb{Q}$ with $C = \{1\}$, the primes that split completely in $K$ have Dirichlet density
$1/[K : \mathbb{Q}] > 0$. Second, a nonzero element of $\mathcal{O}_K$ lies in only finitely many prime ideals of
$\mathcal{O}_K$, hence in $\lambda_\ell$ for only finitely many $\ell$.
(8.5) For $p \nmid N$ and every $\ell \in L$ with $\ell \ne p$, $1 - a_p T + \varepsilon(p) T^2$ is congruent modulo $\lambda_\ell$ to an
element of $Y$. As $L$ is infinite and $Y$ is finite, one $R \in Y$ serves for infinitely many $\ell$, so each coefficient of
$1 - a_p T + \varepsilon(p) T^2 - R(T)$ lies in $\lambda_\ell$ for infinitely many $\ell$ and is $0$ by the second fact. This is part 1.
(8.6) Let $L'$ be the set of $\ell \in L$ with $\ell > A$ such that distinct elements of $Y$ stay distinct modulo $\lambda_\ell$.
The set $L \smallsetminus L'$ is finite: for each of the finitely many pairs $R \ne S$ of elements of $Y$, some coefficient of
$R - S$ is a nonzero element of $\mathcal{O}_K$, which lies in $\lambda_\ell$ for only finitely many $\ell$ by the second fact; so
$L'$ is infinite. For $\ell \in L'$,
[the lift to characteristic 0](lifts-of-the-representations-mod-l.md),
which uses the hypothesis of §8.5 that $K$ contains the $n$-th roots of unity for every $n \le A$ (the residue field
$\mathbb{F}_\ell$ alone does not suffice), gives $\rho \colon G \to \mathrm{GL}_2(\mathcal{O}_{\lambda_\ell}) \subset \mathrm{GL}_2(\mathbb{C})$ with finite
image, unramified outside $N\ell$, with
$\det(1 - F_{\rho,p} T) \in Y$ congruent modulo $\lambda_\ell$ to $1 - a_p T + \varepsilon(p) T^2$, also in $Y$ by part 1, for $p \nmid N\ell$;
so the two are equal, since $\ell \in L'$. The same construction at another $\ell' \in L'$ gives $\rho'$ with the same polynomials for
$p \nmid N\ell'$, so $\rho \cong \rho'$ by
[the lemma on Frobenius polynomials](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), applied to the
primes not dividing $N\ell\ell'$; as $\rho'$ is unramified at $\ell$, $\rho$ is unramified outside $N$, and the equality holds for every
$p \nmid N$.

## Depends on

- [Modular forms of type (k, ε) on Γ₀(N)](../../modular-forms-of-type-k-epsilon.md), for cusp forms of type $(1, \varepsilon)$ and the operators $T_p$
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for the conventions on unramified representations and Frobenius elements

## Proof depends on

- [Hecke polynomials of a weight-one cusp form modulo λ_ℓ](hecke-polynomials-modulo-lambda.md), for the congruences of §8.5
- [Chebotarev density theorem](../../../../adeles-class-field-theory/chebotarev-density-theorem.md), applied to the Galois extension $K$ of $\mathbb{Q}$ with $C = \{1\}$, for the infinitude of $L$ (§§8.5–8.6): the primes that split completely in $K$ have Dirichlet density $1/[K : \mathbb{Q}] > 0$
- [Lifts of the representations modulo ℓ to characteristic 0](lifts-of-the-representations-mod-l.md), for the representation $\rho$ attached to $\ell \in L'$
- [Semisimple Galois representations with the same Frobenius polynomials are isomorphic](../equal-frobenius-polynomials-proof/semisimple-galois-representations-with-equal-frobenius-polynomials.md), for $\rho \cong \rho'$

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.5, pp. 525–526 ("autrement dit les polynômes
  $1 - a_p T + \varepsilon(p) T^2$ appartiennent à Y"); §8.6, p. 526; Théorème 4.1 and (4.1.1), pp. 513–514; Corollaire 4.2,
  p. 514; §3.1, pp. 512–513, for representations into $\mathbf{GL}_2(\mathbf{C})$ with $\mathbf{C}$ discrete.
