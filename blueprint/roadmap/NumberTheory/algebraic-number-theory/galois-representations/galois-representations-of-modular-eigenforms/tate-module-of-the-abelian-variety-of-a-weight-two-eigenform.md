# Tate module of the abelian variety attached to a weight-two eigenform

This node is still to be broken down. Let $N \ge 5$, let $J_{\mathbb{Q}}$ be the Jacobian of $X_1(N)_{\mathbb{Q}}$, the generic
fibre of the Jacobian $J$ of the [modular curve $X_1(N)$ over $\mathbb{Z}[1/N]$](modular-curve-x1-n-over-z-1-over-n.md),
and let the Hecke algebra $\mathbb{T}_1(N)$ act on $J$ through the $(\ )_*$-operators of
[Hecke operators on the Jacobian of X₁(N)](hecke-operators-on-the-jacobian-of-x1-n.md), which induce the
classical $T_p$ and $\langle n \rangle$ on $S_2(\Gamma_1(N))$ by
[Comparison of X₁(N) and its Hecke operators with the analytic modular curve](comparison-of-x1-n-with-the-analytic-modular-curve.md).

Let $f = \sum_{n \ge 1} a_n(f) q^n \in S_2(\Gamma_1(N))$, $q = e^{2\pi i \tau}$, be a normalized eigenform: a
[cusp form](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for
[$\Gamma_1(N)$](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md) with $a_1(f) = 1$ that
is an eigenvector of the [Hecke operators](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)
$T_p$ for all primes $p$ and of the diamond operators $\langle n \rangle$, $n \in (\mathbb{Z}/N\mathbb{Z})^\times$. Let
$\chi$ be its nebentypus, $\langle n \rangle f = \chi(n) f$, let
$\theta_f \colon \mathbb{T}_1(N) \to \mathbb{C}$ send each $T$ to its eigenvalue on $f$, so $\theta_f((T_p)_*) = a_p(f)$ and
$\theta_f(\langle n \rangle_*) = \chi(n)$, let $K_f = \mathbb{Q}(a_n(f) : n \ge 1) \subset \mathbb{C}$, and let
$\mathfrak{p}_f = \ker \theta_f$. Let

$$A_f = J_{\mathbb{Q}} / \mathfrak{p}_f J_{\mathbb{Q}}$$

be the [quotient](../../../../AlgebraicGeometry/abelian-varieties/quotient-by-an-abelian-subvariety.md) of $J_{\mathbb{Q}}$ by
its abelian subvariety $\mathfrak{p}_f J_{\mathbb{Q}}$, the sum of the images of the elements of $\mathfrak{p}_f$; it is an
abelian variety over $\mathbb{Q}$, and $\mathbb{T}_1(N)$ acts on it through $\mathbb{T}_1(N)/\mathfrak{p}_f$, whence an action of
$K_f$, identified with $(\mathbb{T}_1(N)/\mathfrak{p}_f) \otimes_{\mathbb{Z}} \mathbb{Q}$ by $\theta_f$, on $A_f$ in the isogeny category.
Then, for every prime $\ell$:

1. $V_\ell(A_f) = \mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} \varprojlim_n A_f[\ell^n](\overline{\mathbb{Q}})$ is a free
   $\mathbb{Q}_\ell \otimes_{\mathbb{Q}} K_f$-module of rank $2$, on which $G_{\mathbb{Q}} = \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ acts
   continuously and $\mathbb{Q}_\ell \otimes K_f$-linearly, unramified at every prime $p \nmid N\ell$;
2. the quotient map $J_{\mathbb{Q}} \to A_f$ induces a surjection, compatible with the actions of $G_{\mathbb{Q}}$ and of
   $\mathbb{T}_1(N)$, from $V_\ell(J_{\mathbb{Q}}) = \mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} \varprojlim_n J_{\mathbb{Q}}[\ell^n](\overline{\mathbb{Q}})$
   onto $V_\ell(A_f)$, whose kernel is $\mathfrak{p}_f V_\ell(J_{\mathbb{Q}})$.

For a newform $f$ of level $N$, Conrad's Theorem 5.14 also gives the characteristic polynomial
$X^2 - (1 \otimes a_p(f)) X + 1 \otimes p\,\chi(p)$ of $\mathrm{Frob}_p$ on $V_\ell(A_f)$ over $\mathbb{Q}_\ell \otimes_{\mathbb{Q}} K_f$ for
every prime $p \nmid N\ell$. For every normalized eigenform, new or not,
[Galois representations attached to weight-two eigenforms](galois-representations-attached-to-weight-two-eigenforms.md)
obtains the characteristic polynomials of Frobenius on the factors of $V_\ell(A_f)$ at the places of $K_f$ over $\ell$
from 2 and from those on $V_\ell(J_{\mathbb{Q}})$ over $\mathbb{Q}_\ell \otimes \mathbb{T}_1(N)$.

Over $\mathbb{C}$, $A_f$ is isomorphic to Shimura's abelian variety: under the
[comparison of $J$ with the Jacobian of $\mathfrak{H}^*/\Gamma_1(N)$](comparison-of-x1-n-with-the-analytic-modular-curve.md), the abelian subvariety
$\mathfrak{p}_f J_{\mathbb{C}}$ is the abelian subvariety $C$ of
[Shimura's abelian subvariety $C$ and the quotient](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/abelian-subvariety-c-and-the-quotient.md) for $\Gamma = \Gamma_1(N)$ and $f$,
so $A_{f,\mathbb{C}} \cong A_{\mathbb{C}}$, compatibly with the actions of $K_f$, for the abelian variety $A$ with its embedding $\theta$ of
[Shimura's abelian variety attached to a weight-two eigenform](../../../modular-forms-q-series/modular-forms/shimura-abelian-variety-of-an-eigenform.md), whose
part (iii) gives $\dim A_f = [K_f : \mathbb{Q}]$. Diamond and Im introduce this quotient with a reference to that theorem.

## Depends on

- [Hecke operators on the Jacobian of X₁(N) over Z[1/N]](hecke-operators-on-the-jacobian-of-x1-n.md), for $J_{\mathbb{Q}}$ and the action of $\mathbb{T}_1(N)$
- [Cusp form](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_1(N))$
- [Congruence subgroup $\Gamma_1(N)$](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for the eigenform condition
- [Quotient of an abelian variety by an abelian subvariety](../../../../AlgebraicGeometry/abelian-varieties/quotient-by-an-abelian-subvariety.md), for $A_f$
- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $\mathbb{Q}$
- [Rational Tate modules](../tate-modules/rational-tate-module.md), for $V_\ell(A_f)$ and $V_\ell(J_{\mathbb{Q}})$
- [Comparison of X₁(N) and its Hecke operators with the analytic modular curve](comparison-of-x1-n-with-the-analytic-modular-curve.md), for the comparison of $J_{\mathbb{C}}$ and its Hecke operators with the Jacobian of $\mathfrak{H}^*/\Gamma_1(N)$ and Shimura's $\xi_n$
- [Homomorphism of the Hecke algebra onto the field of an eigenform](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/homomorphism-of-the-hecke-algebra-onto-the-coefficient-field.md), for the identification of $(\mathbb{T}_1(N)/\mathfrak{p}_f) \otimes \mathbb{Q}$ with $K_f$
- [Shimura's abelian variety attached to a weight-two eigenform](../../../modular-forms-q-series/modular-forms/shimura-abelian-variety-of-an-eigenform.md), for the abelian variety $A$ and its embedding $\theta$ of $K_f$, with $A_{f,\mathbb{C}} \cong A_{\mathbb{C}}$

## Proof depends on

- [Frobenius on the Tate module of J₁(N)](frobenius-on-the-tate-module-of-j1-n.md), for the continuous representation $\rho_{N,\ell}$ of $G_{\mathbb{Q}}$ on $V_\ell(N) = V_\ell(J_{\mathbb{Q}})$, unramified at every $p \nmid N\ell$ and commuting with $\mathbb{T}_1(N)$, which 2 carries to $V_\ell(A_f)$
- [The rational Tate module of J₁(N) is free of rank two over the Hecke algebra](tate-module-of-j1-n-is-free-over-the-hecke-algebra.md), for $V_\ell(N)$ free of rank $2$ over $\mathbb{Q}_\ell \otimes \mathbb{T}_1(N)$, so that $V_\ell(N)/\mathfrak{p}_f V_\ell(N)$ is free of rank $2$ over $\mathbb{Q}_\ell \otimes K_f$
- [The ideal $\mathfrak{U}$ of the Hecke algebra attached to an eigenform](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/ideal-of-the-hecke-algebra-attached-to-an-eigenform.md) and [Shimura's abelian subvariety $C$ and the quotient](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/abelian-subvariety-c-and-the-quotient.md), for $\mathfrak{p}_f J_{\mathbb{C}} = C$: an element of $\mathfrak{U} \cap \operatorname{End}(J)$ has a nonzero integer multiple in $\mathfrak{p}_f$, with the same image
- [Néron model of an abelian variety](../../../../AlgebraicGeometry/abelian-varieties/neron-model.md), for Poincaré's reducibility theorem of its expansion note, which gives the exactness of $V_\ell(B') \to V_\ell(B) \to V_\ell(A) \to 0$ for an exact sequence $B' \to B \to A \to 0$ of abelian varieties, and so 2

## Expansion

This node is still to be broken down. A good expansion states and links:

- the abelian subvariety $\mathfrak{p}_f J_{\mathbb{Q}}$ and the quotient $A_f$ over $\mathbb{Q}$, with the induced action of
  $\mathbb{T}_1(N)/\mathfrak{p}_f$; over $\mathbb{C}$ these are, through the comparison page, Shimura's $C$ and, up to isomorphism, the quotient of
  [Shimura's abelian subvariety $C$ and the quotient](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/abelian-subvariety-c-and-the-quotient.md), and the identification of
  $(\mathbb{T}_1(N)/\mathfrak{p}_f) \otimes \mathbb{Q}$ with $K_f$ through $\theta_f$ is the homomorphism $\rho$ of
  [Homomorphism of the Hecke algebra onto the field of an eigenform](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/homomorphism-of-the-hecke-algebra-onto-the-coefficient-field.md),
  with kernel [the ideal $\mathfrak{U}$](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/ideal-of-the-hecke-algebra-attached-to-an-eigenform.md); what is new here is the $\mathbb{Q}$-rational
  form over the integral Hecke ring of the moduli model. The eigenvalues of the $(T_p)_*$ and $\langle n \rangle_*$ generate $K_f$, as each $a_n(f)$ is a polynomial in
  them and each $\chi(n)$ lies in $K_f$, since $p\,\chi(p) = a_p(f)^2 - a_{p^2}(f)$ for the primes $p \nmid N$, whose classes
  generate $(\mathbb{Z}/N\mathbb{Z})^\times$ (for a newform, Conrad takes the field generated by the $a_p(f)$, $p \nmid N$,
  and places the $a_n(f)$ and the values of $\chi$ in it by weak multiplicity one);
- Poincaré's reducibility theorem over an algebraically closed field and the resulting exactness of $V_\ell$ on
  exact sequences of abelian varieties in characteristic prime to $\ell$ (Conrad, proof of Theorem 5.14);
- the exact sequence $J_{\mathbb{Q}}^r \to J_{\mathbb{Q}} \to A_f \to 0$, $(x_i) \mapsto \sum_i t_i x_i$, for generators
  $t_1, \dots, t_r$ of $\mathfrak{p}_f$, which with that exactness gives 2, and then 1 from 2, the freeness of $V_\ell(N)$
  and the properties of $\rho_{N,\ell}$.

## Sources

- B. Conrad, "The Shimura construction in weight 2", appendix to K. A. Ribet and W. A. Stein,
  *Lectures on Serre's conjectures*, IAS/Park City Mathematics Series; page numbers are those of the
  authors' text at <https://wstein.org/edu/Fall2003/252/references/ribet-stein-serre/ribet-stein.pdf>:
  §5.2, p. 68, for a newform $f$ of level $N$ ("Let $K_f \subset \mathbf{C}$ be the number field generated by $a_p(f)$ for all
  $p \nmid N$ [...] so by weak multiplicity one $a_n(f) \in K_f$ for all $n \ge 1$ and the Nebentypus character $\chi_f$ has
  values in $K_f$"), Definition 5.13, p. 68 ("$A_f$ is the quotient of $\operatorname{Pic}^0_{X_1(N)/\mathbf{Q}}$ by
  $\mathfrak{p}_f \subset \mathbf{T}_1(N)$", with $\mathbf{T}_1(N)$ acting via the $(\ )_*$-action), and
  Theorem 5.14 (Shimura) with its proof, p. 69 ("We have $\dim A_f = [K_f : \mathbf{Q}]$ and $V_\ell(A_f)$ is free of
  rank 2 over $\mathbf{Q}_\ell \otimes_{\mathbf{Q}} K_f$, with $\mathrm{Frob}_p$ having characteristic polynomial
  $X^2 - (1 \otimes a_p(f)) X + 1 \otimes p \chi_f(p)$ for all $p \nmid N\ell$", for that newform), proved from Lemma 5.11,
  Theorem 5.12 and the identification of $V_\ell(A_f)$ with the quotient of $V_\ell(\operatorname{Pic}^0_{X_1(N)/\mathbf{Q}})$ by
  $\mathfrak{p}_f$, which follows from a claim made for every exact sequence ("for any exact sequence $B' \to B \to A \to 0$
  of abelian varieties over a field of characteristic prime to $\ell$, we claim $V_\ell(B') \to V_\ell(B) \to V_\ell(A) \to 0$
  is exact", by "appeal to Poincaré reducibility") and gives 2.
- F. Diamond and J. Im, "Modular forms and modular curves", Canadian Mathematical Society Conference
  Proceedings 17 (1995), cited by section and remark numbers: §12.5, Remark 12.5.6 (for a normalized eigenform $f$
  in $S_2(\Gamma_1(N))$: "we could let $\mathfrak{p} = \ker \theta \cap \mathbf{T}$ and consider the quotient
  $A = J_1(N)/\mathfrak{p}J_1(N)$ [...] the dimension of $A$ is $[K : \mathbf{Q}]$. Moreover
  $\mathrm{Ta}_\ell(A) \otimes_{\mathbf{Z}_\ell} \mathbf{Q}_\ell$ is free of rank two over $K \otimes_{\mathbf{Q}} \mathbf{Q}_\ell$", citing
  Shimura, *On the factors of the jacobian variety of a modular function field*, Theorem 1).
- H. Darmon, F. Diamond and R. Taylor, "Fermat's Last Theorem", page numbers of the authors' text at
  <https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf>: §1.7, pp. 44–46 (for an eigenform
  $f$ on $\Gamma$, "corresponding to a surjective algebra homomorphism $\lambda_f \colon \mathbf{T}_{\mathbf{Q}} \to K_f$, where
  $K_f$ is the field generated over $\mathbf{Q}$ by the Fourier coefficients of $f$", p. 44;
  $I_f = \ker(\lambda_f) \cap \mathbf{T}_{\mathbf{Z}}$, Definition 1.44 "$A_f = J_\Gamma / I_f J_\Gamma$",
  Lemma 1.46 and the sentence after it ("$A_f$ is an abelian variety of dimension $d = [K_f : \mathbf{Q}]$") and Lemma 1.48 ("The module $T_\ell(A_f) \otimes \mathbf{Q}_\ell$ is a free
  module of rank 2 over $K_f \otimes \mathbf{Q}_\ell$")).
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228, Springer
  (2005): §6.6, "Eigenforms, Abelian varieties, and Modularity", p. 240, and §9.5, "Galois representations and
  modular forms", p. 386, from the table of contents; the sections themselves were not read.
