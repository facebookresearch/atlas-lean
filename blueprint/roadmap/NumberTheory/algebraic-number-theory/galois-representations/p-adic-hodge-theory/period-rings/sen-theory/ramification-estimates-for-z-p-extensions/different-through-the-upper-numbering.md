# The different through the ramification groups

Let $L/K$ be a finite Galois extension of local fields (complete discretely valued fields whose residue fields are perfect of characteristic $p > 0$) with group $G$, normalized valuations $v_L$ and $v_K$ (so that $v_K = v_L/|G_0|$ on $L$), ramification groups $G_i$ in the lower numbering, and $G_u$ ($u \ge -1$ real) and $G^v$ ($v \ge -1$) as on [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md). Fix $x \in \mathcal{O}_L$ generating $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra, and for $s \in G$, $s \ne 1$, put $i_G(s) = v_L(s(x) - x)$, so that $s \in G_i$ if and only if $i_G(s) \ge i + 1$. Then

$$v_L(\mathfrak{D}_{L/K}) = \sum_{s \ne 1} i_G(s) = \sum_{i=0}^{\infty} (|G_i| - 1) = \int_{-1}^{\infty} (|G_u| - 1)\,du = |G_0| \int_{-1}^{\infty} (1 - |G^v|^{-1})\,dv, \qquad (1.53)$$

and hence

$$v_K(\mathfrak{D}_{L/K}) = \int_{-1}^{\infty} (1 - |G^v|^{-1})\,dv. \qquad (1.54)$$

The first equality is Fontaine–Ouyang's Proposition 1.80: if $L = K[x]$ with $\mathcal{O}_L = \mathcal{O}_K[x]$ and $f$ is the minimal polynomial of $x$, then $\mathfrak{D}_{L/K} = (f'(x))$; here $f = \prod_{s \in G}(X - s(x))$, so $f'(x) = \prod_{s \ne 1}(x - s(x))$. Mathlib proves Proposition 1.80 in the form `conductor_mul_differentIdeal` (the conductor of $\mathcal{O}_K[x]$ times the different is $(f'(x))$, and the conductor is the unit ideal when $\mathcal{O}_K[x] = \mathcal{O}_L$), with `aeval_derivative_mem_differentIdeal`. The last equality is the change of variables $v = \varphi_{L/K}(u)$.

## Depends on

- [Ramification groups of local fields](../../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for the groups $G_i$
- [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for $G_u$ and $G^v$

## Proof depends on

- [Monogenicity of extensions with separable residue field extension](../../../../../../../RingTheory/ramification/monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md), for the generator $x$ of $\mathcal{O}_L$ over $\mathcal{O}_K$ (the residue extension is separable as the residue field of $K$ is perfect)
- [Ramification groups of local fields](../../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for $s \in G_i \iff v_L(s(x) - x) \ge i + 1$ when $x$ generates $\mathcal{O}_L$, which gives the second and third equalities of (1.53)
- [Upper numbering of ramification groups](../../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for $\varphi_{L/K}'(u) = (G_0 : G_u)^{-1}$ off the integers and $G^{\varphi_{L/K}(u)} = G_u$, in the change of variables of the last equality of (1.53)

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.3, $\Phi$ (1.39), p. 26, and Proposition 1.69, pp. 26–27; (1.43)–(1.44), p. 28; §1.3.5, Proposition 1.80 with Lemma 1.81 and their proofs, p. 31; Proposition 1.82, pp. 31–32, with its proof, p. 32 ((1.53), (1.54)).
