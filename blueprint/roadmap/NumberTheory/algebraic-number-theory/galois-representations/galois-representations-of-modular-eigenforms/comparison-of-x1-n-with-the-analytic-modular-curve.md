# Comparison of X₁(N) and its Hecke operators with the analytic modular curve

This node is still to be broken down. Let $N \ge 5$, let $X_1(N)$ be the
[modular curve over $\mathbb{Z}[1/N]$](modular-curve-x1-n-over-z-1-over-n.md), $J$ its Jacobian with the operators
$(T_p)_*$ and $\langle n \rangle_*$ of [Hecke operators on the Jacobian of X₁(N)](hecke-operators-on-the-jacobian-of-x1-n.md),
and let $J_{\Gamma_1(N)}$ be the Jacobian of the
[modular curve $X_{\Gamma_1(N)}$ of the group $\Gamma_1(N)$ of level $N$](../../../modular-forms-q-series/modular-forms/modular-curve-of-a-group-of-level-n.md), with
$J_{\Gamma_1(N)}(\mathbb{C})$ the Jacobian of $\mathfrak{H}^*/\Gamma_1(N)$, and its
[Hecke endomorphisms $\xi_n$ and correspondences $\{\Gamma_1(N) \alpha \Gamma_1(N)\}$](../../../modular-forms-q-series/modular-forms/hecke-endomorphisms-of-the-modular-jacobian.md).
The isomorphism of compact Riemann surfaces $X_1(N)(\mathbb{C}) \cong \mathfrak{H}^*/\Gamma_1(N)$ of the first page, under
which the pair $\bigl(\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau), 1/N\bigr)$ is the class of $\tau$, induces an isomorphism of complex
abelian varieties

$$\iota \colon J_{\mathbb{C}} \xrightarrow{\ \sim\ } J_{\Gamma_1(N), \mathbb{C}}$$

under which, for every prime $p$, $(T_p)_*$ corresponds to $\xi_p$, and, for every $n \in (\mathbb{Z}/N\mathbb{Z})^\times$,
$\langle n \rangle_*$ corresponds to $\{\Gamma_1(N) \sigma \Gamma_1(N)\}$ for any $\sigma \in \Gamma_0(N)$ whose lower right entry is
congruent to $n$ modulo $N$: $\iota \circ (T_p)_* = \xi_p \circ \iota$ and
$\iota \circ \langle n \rangle_* = \{\Gamma_1(N) \sigma \Gamma_1(N)\} \circ \iota$.

The comparison is over $\mathbb{C}$; both $J$ and $J_{\Gamma_1(N)}$ are abelian varieties over $\mathbb{Q}$, and comparing them over
$\mathbb{Q}$ would compare the moduli model with Shimura's standard model, which this page does not state.

## Depends on

- [The modular curve X₁(N) over Z[1/N]](modular-curve-x1-n-over-z-1-over-n.md), for $X_1(N)$ and its complex uniformization
- [Hecke operators on the Jacobian of X₁(N) over Z[1/N]](hecke-operators-on-the-jacobian-of-x1-n.md), for $J$, $(T_p)_*$ and $\langle n \rangle_*$
- [Modular curve of a group of level $N$ and its standard model over $\mathbb{Q}$](../../../modular-forms-q-series/modular-forms/modular-curve-of-a-group-of-level-n.md), for $X_{\Gamma_1(N)}$ and $\mathfrak{H}^*/\Gamma_1(N)$
- [Hecke endomorphisms $\xi_n$ of the Jacobian of a modular curve](../../../modular-forms-q-series/modular-forms/hecke-endomorphisms-of-the-modular-jacobian.md), for $\xi_p$ and $\{\Gamma_1(N) \sigma \Gamma_1(N)\}$
- [Congruence subgroup $\Gamma_0(N)$](../../../modular-forms-q-series/modular-forms/congruence-subgroup-gamma0.md), for $\sigma$

## Proof depends on

- [Weight-two cusp forms as holomorphic $1$-forms on the modular Jacobian](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/cusp-forms-as-one-forms-on-the-modular-jacobian.md), for the isomorphism $\mu$ of $S_2(\Gamma_1(N))$ with the holomorphic $1$-forms on $J_{\Gamma_1(N)}(\mathbb{C})$
- [Hecke operators on cusp forms and Hecke endomorphisms of the Jacobian](../../../../AlgebraicGeometry/algebraic-curves/shimura-construction-of-the-abelian-variety/hecke-operators-and-hecke-endomorphisms-under-mu.md), for the action of $\xi_p$ and $\{\Gamma_1(N) \sigma \Gamma_1(N)\}$ on $1$-forms, which is the classical $T_p$ and $\langle n \rangle$ under $\mu$; $(T_p)_*$ and $\langle n \rangle_*$ induce the same operators, and an endomorphism of a complex torus is determined by its action on the holomorphic $1$-forms

## Expansion

This node is still to be broken down. A good expansion states and links:

- the identification of $X_1(N)(\mathbb{C})$ with $\mathfrak{H}^*/\Gamma_1(N)$, of Picard and Albanese functoriality with pullback and
  pushforward on the Jacobians of compact Riemann surfaces, and so of $\operatorname{Pic}^0(\pi_1)$, $\operatorname{Alb}(\pi_2)$ and
  $\operatorname{Alb}(I_n)$ with the analytic maps $\pi_1^*$, $(\pi_2)_*$ and $\sigma_*$ of
  [Hecke endomorphisms of the Jacobian of a modular curve](../../../modular-forms-q-series/modular-forms/hecke-endomorphisms-of-the-modular-jacobian.md), through the
  moduli interpretation of the $p$-isogenies of $\bigl(\mathbb{C}/(\mathbb{Z} + \mathbb{Z}\tau), 1/N\bigr)$ (Darmon–Diamond–Taylor, §1.2–1.3);
- the faithfulness of the action of endomorphisms of a complex torus on its tangent space, and Conrad's claim that the
  $(\ )_*$-operators induce the classical $T_p$ and $\langle n \rangle$ (Conrad, after Definition 5.6).

## Sources

- B. Conrad, "The Shimura construction in weight 2", appendix to K. A. Ribet and W. A. Stein,
  *Lectures on Serre's conjectures*, IAS/Park City Mathematics Series; page numbers are those of the
  authors' text at <https://wstein.org/edu/Fall2003/252/references/ribet-stein-serre/ribet-stein.pdf>:
  §5.1, Definitions 5.5 and 5.6, pp. 63–64 ("We claim that the above $(\ )_*$ operators [...] induce exactly the classical
  action of $T_p$ and $\langle n \rangle$ on $S_2(\Gamma_1(N), \mathbf{C})$"); §5.2, pp. 66–68.
- H. Darmon, F. Diamond and R. Taylor, "Fermat's Last Theorem", page numbers of the authors' text at
  <https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf>: §1.2–1.3 (the $p + 1$ curves with
  $\Gamma_1(N)$-structure that are images of $\bigl(\mathbb{C}/\langle \tau, 1 \rangle, \tfrac{1}{N}\bigr)$ by a $p$-isogeny, and the
  diamond operator $(E, P) \mapsto (E, dP)$ with $\langle d \rangle(\Gamma\tau) = \Gamma(\gamma\tau)$ for $\gamma \in \Gamma_0(N)$ with
  lower right entry $d$).
