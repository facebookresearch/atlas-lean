# Residue Galois group as the quotient by inertia

Let a finite group $G$ act by ring automorphisms on a local ring $B$ with maximal ideal $\mathfrak{m}_B$, let $A$ be a
commutative ring with an algebra map to $B$ whose image is exactly the subring of $G$-fixed elements of $B$
(`Algebra.IsInvariant A B G`), and let $\mathfrak{p}$ be an ideal of $A$ lying under $\mathfrak{m}_B$. Then the map
sending $\sigma \in G$ to the automorphism $b \bmod \mathfrak{m}_B \mapsto \sigma(b) \bmod \mathfrak{m}_B$ of the
$A/\mathfrak{p}$-algebra $B/\mathfrak{m}_B$ induces an isomorphism

$$G_{-1}/G_0 = G/G_0 \xrightarrow{\ \sim\ } \operatorname{Aut}_{A/\mathfrak{p}}(B/\mathfrak{m}_B),$$

where $G_0$ is the inertia subgroup, the ramification group of index $0$ at $\mathfrak{m}_B$ of
[Ramification groups of a finite Galois extension of local fields](../ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md).

For a finite Galois extension $L/K$ of complete discretely valued fields whose residue fields $k_L \supseteq k_K$ are
perfect of characteristic $p > 0$, $G = \operatorname{Gal}(L/K)$, $B = \mathcal{O}_L$, $A = \mathcal{O}_K$ and
$\mathfrak{p} = \mathfrak{m}_K$, this gives $G/G_0 \cong \operatorname{Aut}(k_L/k_K)$. The extension $k_L/k_K$ is then
Galois: by [Order of the inertia group](../../../NumberTheory/algebraic-number-theory/discriminants-ramification/card-inertia-eq-ramification-idx-in-mul.md), $(G_0 : 1) = e(L/K)$, so that
$\operatorname{Aut}(k_L/k_K)$ has order $[L : K]/e(L/K) = [k_L : k_K]$; hence

$$G_{-1}/G_0 \cong \operatorname{Gal}(k_L/k_K).$$

The map from $G$ is `IsLocalRing.residueAutHom`, surjective by `IsLocalRing.residueAutHom_surjective` with kernel $G_0$
by `IsLocalRing.ker_residueAutHom`, built on Mathlib's `Ideal.Quotient.stabilizerHom`, the stabilizer of
$\mathfrak{m}_B$ being all of $G$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.1, p. 24, the short exact sequence $1 \to \operatorname{Gal}(L_1/L_0) \to \operatorname{Gal}(L_1/K) \to
  \operatorname{Gal}(k_L/k) \to 1$ in the passage after Remark 1.65, pp. 23–24; §1.3.2, p. 24, item (ii), $G_K/I_K = \operatorname{Gal}(K^{\mathrm{ur}}/K)
  = \operatorname{Gal}(\bar k/k)$, the same statement for the absolute Galois group.
- The Stacks Project, Section 15.114 (tag 09E3): Definition 15.114.3 (the decomposition group $D$ of a maximal ideal
  $\mathfrak{m}$ of the integral closure of a discrete valuation ring in a finite Galois extension, and the inertia
  group, the kernel of $D \to \operatorname{Aut}(\kappa(\mathfrak{m})/\kappa_A)$) and Lemma 15.114.4 (the extension
  $\kappa(\mathfrak{m})/\kappa$ is normal and $D \to \operatorname{Aut}(\kappa(\mathfrak{m})/\kappa)$ is surjective; if
  $\kappa(\mathfrak{m})/\kappa$ is separable, it is Galois and $D \to \operatorname{Gal}(\kappa(\mathfrak{m})/\kappa)$ is
  surjective).
