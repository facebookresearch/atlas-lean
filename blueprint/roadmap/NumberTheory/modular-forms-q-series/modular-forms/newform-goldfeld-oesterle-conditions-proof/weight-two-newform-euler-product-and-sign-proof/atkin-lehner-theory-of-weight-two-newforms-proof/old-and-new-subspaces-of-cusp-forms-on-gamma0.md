# Old and new subspaces of cusp forms on Γ0(N)

Let $N \ge 1$ and $k \in \mathbb{Z}$, and write $S_k(\Gamma_0(N))$ for the cusp forms of weight $k$ on
$\Gamma_0(N)$, with Petersson pairing $\langle \cdot, \cdot \rangle$.

- The **old subspace** $S_k(\Gamma_0(N))^{\mathrm{old}}$ is the subspace spanned by the forms
  $g \mid_k \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$, that is $z \mapsto d^{k-1} g(dz)$, for every
  $R \ne N$ and $d \ge 1$ with $dR \mid N$ and every $g \in S_k(\Gamma_0(R))$.
- The **new subspace** $S_k(\Gamma_0(N))^{\mathrm{new}}$ is the set of $f \in S_k(\Gamma_0(N))$ with
  $\langle h, f \rangle = 0$ for every old form $h$.
- A **normalized newform of weight $2$ and level $N$** is a form
  $f = \sum_{n \ge 1} a_n q^n \in S_2(\Gamma_0(N))^{\mathrm{new}}$ with $a_1 = 1$ and $T_\ell f = a_\ell f$
  for every prime $\ell \nmid N$.

By the positivity of the Petersson pairing, only $0$ is both old and new. The Hecke operators $T_\ell$,
$\ell \nmid N$, commute with $g \mapsto g \mid_k \operatorname{diag}(d, 1)$, so they preserve the old
subspace; being self-adjoint, they also preserve the new one.

Our old and new subspaces for $\Gamma_0(N)$ are the trivial-character case of the $\Gamma_1(N)$, character-$\varepsilon$ definitions
[the old forms of $S_k(N, \varepsilon)$](../../../../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/old-submodule.md) and
[the new subspace of type $(k, \varepsilon)$](../../../../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/mem-new-subspace.md); the newform definition and Hecke stability above are ours.

## Depends on

- [Hecke operator](../../../hecke-operators/hecke-operator.md), for $T_\ell$
- [Petersson inner product of cusp forms](../../../petersson-inner-product/petersson.md), for the orthogonal complement
- [Level-raising map g ↦ g(dτ)](../../../oldforms-and-level-raising/rescale-lin.md), for the spanning set of the old subspace
- [The old forms of $S_k(N, \varepsilon)$](../../../../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/old-submodule.md), whose trivial-character case is the old subspace
- [The new subspace of type $(k, \varepsilon)$](../../../../../algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/analytic-input-steps/proof-of-rankin-bound/mem-new-subspace.md), whose trivial-character case is the new subspace

## Sources

- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, §11.1, Definitions 11.1.2
  (old subspace), 11.1.6 (new subspace) and 11.1.8 (newform); the stability of both subspaces under $T_p$,
  $(p, MN) = 1$, is stated after Definition 11.1.2 and after Definition 11.1.6,
  https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Definition 2.3 and Corollary 2.6 (for $\Gamma_1(N)$),
  https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
- D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, §2 (the maps $i_d$),
  https://arxiv.org/abs/math/9903131
