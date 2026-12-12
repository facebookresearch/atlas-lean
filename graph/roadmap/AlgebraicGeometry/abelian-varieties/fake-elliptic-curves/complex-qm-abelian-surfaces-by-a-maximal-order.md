# Complex abelian surfaces with quaternionic multiplication by a maximal order

Let $B$ be an indefinite quaternion algebra over $\mathbb{Q}$ of discriminant $D$, with standard
involution $\alpha \mapsto \bar\alpha$, let $\iota_\infty \colon B \hookrightarrow B_\mathbb{R} \simeq
\mathrm{M}_2(\mathbb{R})$ be a splitting over $\mathbb{R}$, extended to $\iota_\infty \colon B
\hookrightarrow B_\mathbb{C} \simeq \mathrm{M}_2(\mathbb{C})$, let $\mathcal{O} \subset B$ be a maximal
order, and let $\mu \in \mathcal{O}$ be a principal polarization on $\mathcal{O}$, that is,
$\mu^2 + D = 0$; put $\alpha^* = \mu^{-1} \bar\alpha \mu$ for $\alpha \in B$.

A principally polarized complex abelian surface is a complex torus $A = V/\Lambda$,
$\dim_\mathbb{C} V = 2$, with a principal Riemann form $E$: an alternating $\mathbb{Z}$-bilinear
$E \colon \Lambda \times \Lambda \to \mathbb{Z}$ whose real extension $E_\mathbb{R}$ satisfies
$E_\mathbb{R}(ix, iy) = E_\mathbb{R}(x, y)$, with $(x, y) \mapsto E_\mathbb{R}(ix, y)$ symmetric and
positive definite, and with elementary divisors $1, 1$. Its Rosati involution $\dagger$ on
$\operatorname{End}(A)$ is given by $E(x, \alpha y) = E(\alpha^\dagger x, y)$ for $x, y \in \Lambda$.
A QM structure by $(\mathcal{O}, \mu)$ on $A$ is an injective ring homomorphism
$\iota \colon \mathcal{O} \hookrightarrow \operatorname{End}(A)$ with $\iota(\alpha)^\dagger =
\iota(\alpha^*)$ for all $\alpha \in B$; a homomorphism of pairs $(A, \iota) \to (A', \iota')$ is a
homomorphism of complex tori that respects the Riemann forms and the QM structures.

Let $\mathcal{H}$ be the upper half-plane $\{z \in \mathbb{C} : \operatorname{Im} z > 0\}$. For
$\tau \in \mathcal{H}$ let $\Lambda_\tau = \iota_\infty(\mathcal{O}) \binom{\tau}{1} \subset
\mathbb{C}^2$, a lattice, $A_\tau = \mathbb{C}^2 / \Lambda_\tau$, $\iota_\tau \colon \mathcal{O} \to
\operatorname{End}(A_\tau)$ the injective ring homomorphism induced by $\iota_\infty$, and

$$E_\tau\Bigl(x \tbinom{\tau}{1}, y \tbinom{\tau}{1}\Bigr) = \frac{1}{D} \operatorname{trd}\bigl(\iota_\infty(\mu)\, x \bar y\bigr) \qquad (x, y \in \iota_\infty(\mathcal{O})).$$

The sign of $\mu$ is fixed, replacing $\mu$ by $-\mu$ if needed (which leaves $*$ unchanged), so
that $E_\tau$ is a Riemann form for every $\tau$. Let $\mathcal{O}^1$ be the group of elements of
$\mathcal{O}$ of reduced norm $1$ and $\Gamma = \iota_\infty(\mathcal{O}^1)/\{\pm 1\} \subseteq
\mathrm{PSL}_2(\mathbb{R})$, acting on $\mathcal{H}$ by linear fractional transformations. Then:

1. for every $\tau \in \mathcal{H}$, $A_\tau$ with $E_\tau$ and $\iota_\tau$ is a principally
   polarized complex abelian surface with QM by $(\mathcal{O}, \mu)$, and $E_\tau$ is the unique
   principal polarization on $A_\tau$ compatible with $\iota_\tau$;
2. every principally polarized complex abelian surface with QM by $(\mathcal{O}, \mu)$ is isomorphic,
   as such, to $(A_\tau, \iota_\tau)$ for some $\tau \in \mathcal{H}$;
3. the map $\Gamma\tau \mapsto [(A_\tau, \iota_\tau)]$ is a bijection from $\Gamma \backslash
   \mathcal{H}$ onto the isomorphism classes of principally polarized complex abelian surfaces with
   QM by $(\mathcal{O}, \mu)$.

## Depends on

- [Polarization](../polarization.md), for principal polarizations of abelian varieties

## Proof depends on

- [Period matrices of principally polarized complex abelian varieties](../theta-height/period-matrices.md),
  for the normal form of a principal Riemann form used in the proof of item 2

## Sources

- J. Voight, *Quaternion Algebras*, read in the author's corrected edition v1.0.7u (August 5, 2026),
  <https://jvoight.github.io/quat-book.pdf> (the page numbers below are that edition's). The
  published version, Graduate Texts in Mathematics 288 (Springer, 2021), was not read.
  Definition 3.2.4, p. 36 (standard involutions); Definition 33.3.1, p. 596, and 33.3.7, p. 597
  (the upper half-plane $\mathcal{H}^2$ and the action
  of $\mathrm{GL}_2^+(\mathbb{R})$ by linear fractional transformations); Definitions 43.4.1,
  43.4.9, 43.4.14 and 43.4.16, pp. 795–798 (complex tori, Riemann forms, polarized, principal);
  43.4.21, p. 799 (the Rosati involution, (43.4.23)); 43.6, p. 803 (the setting, (43.6.1));
  Definition 43.6.4 and (43.6.8), p. 804 ("A polarization on O is an element μ ∈ O such that
  μ² ∈ Z<0; a polarization is principal if μ² + D = 0"; "α* = μ⁻¹ᾱμ"); Definition 43.6.9,
  pp. 804–805, and Definition 43.6.11, p. 805; 43.6.12 and Main Theorem 43.6.14, p. 805 ("Let
  τ ∈ H². Let Λ_τ := ι∞(O)(τ;1) ⊂ C². Then Λ_τ is a lattice in C², since rk_Z O = 4"; "Let
  Γ = ι∞(O¹)/{±1} ⊆ PSL₂(R). Then the map Γ\H² ↔ {(A, ι) principally polarized complex abelian
  surfaces with QM by (O, μ) up to isomorphism}, Γτ ↦ [(A_τ, ι_τ)] is a bijection."); Lemma
  43.6.16 and the sign convention after it, p. 806 ("we may fix the sign by replacing μ by −μ once
  and for all so that E_τ itself is a Riemann form for all τ"); Lemmas 43.6.22 and 43.6.23,
  pp. 807–808 ("The polarization induced by E is principal."; "E_τ is the unique compatible
  principal polarization on A_τ compatible with ι_τ"); Proposition 43.6.28, p. 808 ("Every
  principally polarized complex abelian surface with QM by (O, μ) is isomorphic as such to one of
  the form (A_τ, ι_τ) for some τ ∈ H²."), with Lemma 43.4.17, p. 798, used in its proof; the proof
  of Main Theorem 43.6.14, pp. 808–809.
