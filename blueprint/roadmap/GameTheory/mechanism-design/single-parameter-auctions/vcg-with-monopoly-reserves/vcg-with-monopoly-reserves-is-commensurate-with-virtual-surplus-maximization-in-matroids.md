# VCG with monopoly reserves is commensurate with virtual-surplus maximization in matroids

In a matroid environment with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ is regular, let $r$ be the monopoly prices and let $W'(v)$ be a measurable choice, for each $v$, of a basis of the matroid restricted to the bidders with $\varphi_i(v_i) \ge 0$ that maximizes $\sum_{i \in W'(v)} \varphi_i(v_i)$. Then $\mathrm{VCG}_r$ is [commensurate](commensurate-mechanisms-earn-half-the-virtual-surplus.md) with $W'$, and $\mathbb{E}[\sum_{i \in W'(v)} \varphi_i(v_i)] \ge \mathbb{E}[M(v)]$ for every truthful, individually rational mechanism $M$ with measurable rules and integrable payments.

## Proof sketch

By regularity, the bidders with $\varphi_i(v_i) \ge 0$ are those meeting their reserves, so every winner of $\mathrm{VCG}_r$ has a nonnegative virtual value and (C1) holds. For (C2), fix $v$; almost surely all values are positive, so the winners $W$ of $\mathrm{VCG}_r$, a maximum-value independent set of the restricted matroid, form a basis of it, as does $W'$. A bijective exchange $f : W' \setminus W \to W \setminus W'$ makes $W \setminus \{f(i)\} \cup \{i\}$ independent, so $p_{f(i)}(v) \ge v_i \ge \varphi_i(v_i)$; summing gives (C2) pointwise. Finally, for any $M$, Myerson's lemma gives $\mathbb{E}[M] \le \mathbb{E}[\sum_i \varphi_i x_i]$, and the winners of $M$ with nonnegative virtual value form an independent set of the restricted matroid, whose virtual surplus is at most that of $W'$.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)
- [Commensurate mechanisms earn half the virtual surplus](commensurate-mechanisms-earn-half-the-virtual-surplus.md)

## Proof depends on

- [Bijective exchange between independent sets of a matroid](bijective-exchange-between-independent-sets-of-a-matroid.md)
- [A VCG winner pays at least the value of a bidder it could be swapped for](a-vcg-winner-pays-at-least-the-value-of-a-bidder-it-could-be-swapped-for.md)
- [Myerson's lemma for single-parameter environments](myersons-lemma-for-single-parameter-environments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Lemma 3.10 and its proof; Section 2, the paragraph after Proposition 2.1 (virtual-surplus maximization gives the optimal truthful mechanism for regular distributions).
