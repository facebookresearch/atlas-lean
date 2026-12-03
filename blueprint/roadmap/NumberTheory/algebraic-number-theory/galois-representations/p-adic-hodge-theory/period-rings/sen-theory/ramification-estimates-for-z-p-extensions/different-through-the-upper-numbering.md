# The different through the ramification groups

Let $L/K$ be a finite Galois extension of local fields (complete discretely valued fields whose residue fields are perfect of characteristic $p > 0$) with group $G$, normalized valuations $v_L$ and $v_K$ (so that $v_K = v_L/|G_0|$ on $L$), ramification groups $G_i$ in the lower numbering, $G_u$ ($u \ge -1$ real) as on [The Herbrand function of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/the-herbrand-function.md), and $G^v$ ($v \ge -1$) as on [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md). Fix $x \in \mathcal{O}_L$ generating $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra, and for $s \in G$, $s \ne 1$, put $i_G(s) = v_L(s(x) - x)$, so that $s \in G_i$ if and only if $i_G(s) \ge i + 1$. Then

$$v_L(\mathfrak{D}_{L/K}) = \sum_{s \ne 1} i_G(s) = \sum_{i=0}^{\infty} (|G_i| - 1) = \int_{-1}^{\infty} (|G_u| - 1)\,du = |G_0| \int_{-1}^{\infty} (1 - |G^v|^{-1})\,dv, \qquad (1.53)$$

and hence

$$v_K(\mathfrak{D}_{L/K}) = \int_{-1}^{\infty} (1 - |G^v|^{-1})\,dv. \qquad (1.54)$$

The first equality is Fontaine–Ouyang's Proposition 1.80: if $L = K[x]$ with $\mathcal{O}_L = \mathcal{O}_K[x]$ and $f$ is the minimal polynomial of $x$, then $\mathfrak{D}_{L/K} = (f'(x))$; here $f = \prod_{s \in G}(X - s(x))$, so $f'(x) = \prod_{s \ne 1}(x - s(x))$. The last equality is the change of variables $v = \varphi_{L/K}(u)$.

## Depends on

- [Different and discriminant ideals](../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/README.md), for the different $\mathfrak{D}_{L/K}$
- [Ramification groups of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-of-a-finite-galois-extension.md), for the groups $G_i$
- [The Herbrand function of a finite Galois extension of local fields](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/the-herbrand-function.md), for $G_u$
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for $G^v$

## Proof depends on

- [Monogenicity of extensions with separable residue field extension](../../../../../../../RingTheory/ramification/monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md), for the generator $x$ of $\mathcal{O}_L$ over $\mathcal{O}_K$ (the residue extension is separable as the residue field of $K$ is perfect)
- [The different of a monogenic extension](../../../../../../../RingTheory/ramification/different-and-discriminant-ideals/different-ideal-eq-span-derivative-of-ad.md), for $\mathfrak{D}_{L/K} = (f'(x))$ (Proposition 1.80), which gives the first equality of (1.53)
- [Ramification groups through a generator of the ring of integers](../../../../../../../RingTheory/ramification/ramification-groups-in-the-lower-numbering/ramification-groups-through-a-generator.md), for $s \in G_i \iff v_L(s(x) - x) \ge i + 1$ when $x$ generates $\mathcal{O}_L$, which gives the second and third equalities of (1.53)
- [Properties of the Herbrand function](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/properties-of-the-herbrand-function.md), for $\varphi_{L/K}'(u) = (G_0 : G_u)^{-1}$ off the integers, in the change of variables of the last equality of (1.53)
- [Upper numbering of the ramification groups of a finite Galois extension](../../../../../../../RingTheory/ramification/herbrand-s-function-and-the-upper-numbering/upper-numbering-of-a-finite-galois-extension.md), for $G^{\varphi_{L/K}(u)} = G_u$, in the same change of variables

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, $\Phi$ (1.39), p. 26, and Proposition 1.69, pp. 26–27; (1.43)–(1.44), p. 28; §1.3.5, Proposition 1.80 with Lemma 1.81 and their proofs, p. 31; Proposition 1.82, pp. 31–32, with its proof, p. 32 ((1.53), (1.54)).
