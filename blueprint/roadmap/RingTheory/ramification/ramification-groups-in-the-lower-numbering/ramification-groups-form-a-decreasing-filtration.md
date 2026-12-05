# Ramification groups form a decreasing filtration by normal subgroups

Let $B$ be a discrete valuation ring with maximal ideal $\mathfrak{m}_B$, let a finite group $G$ act faithfully on $B$ by
ring automorphisms, and for every integer $i$ let $G_i$ be the
[ramification group](ramification-groups-of-a-finite-galois-extension.md) of $G$ at $\mathfrak{m}_B$. Then $G_j \subseteq G_i$
whenever $i \le j$, every $G_i$ is a normal subgroup of $G$, $G_{-1} = G$, $G_0$ is the inertia subgroup (the elements
$\sigma$ with $\sigma(b) - b \in \mathfrak{m}_B$ for all $b \in B$, that is, those acting trivially on the residue field
$B/\mathfrak{m}_B$), and there is an integer $N$ with $G_i = \{1\}$ for every $i \ge N$.

## Remarks

Fontaine and Ouyang (§1.3.1, Proposition 1.59, p. 22) state this for $G = \operatorname{Gal}(L/K)$ acting on
$\mathcal{O}_L$, where $L/K$ is a finite Galois extension of local fields, that is, of complete discrete valuation fields
whose residue fields are perfect of characteristic $p > 0$ (Definition 1.16 and §1.3), and for the indices $i \ge -1$:
"the $G_i$'s form a decreasing sequence of normal subgroups of $G$. Moreover, $G_{-1} = G$, $G_0$ is the inertia
subgroup of $G$ and $G_i = \{1\}$ for $i$ sufficiently large." That action is faithful, as $L$ is the fraction field of
$\mathcal{O}_L$, so it is a case of the statement; for $i < -1$ the group $G_i$ is $G$ by its definition.

## Informally uses

- [Ramification groups through a generator of the ring of integers](ramification-groups-through-a-generator.md): the
  source defines $G_i$ by the equivalent conditions of Lemma 1.58, among them $v_L(s(x) - x) \ge i + 1$ for the generator $x$ (Proposition 1.59), which gives $G_i = \{1\}$ once
  $i + 1 > v_L(s(x) - x)$ for every $s \ne 1$.
- [Monogenicity of extensions with separable residue field extension](../monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md):
  for the generator $x$ of $\mathcal{O}_L$ as an $\mathcal{O}_K$-algebra, which the source fixes at the start of §1.3.1;
  the residue extension is separable because the residue field of $K$ is perfect.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft, the version read being the
  authors' copy with its preface dated 24 May 2022, http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf: Definition 1.16
  (local fields), §1.3 (the setting), §1.3.1, p. 22, Lemma 1.58, and Proposition 1.59 and its proof (normality through
  the action on $\mathcal{O}_L/\mathfrak{m}_L^{i+1}$; "The remaining parts follow just by definition").
