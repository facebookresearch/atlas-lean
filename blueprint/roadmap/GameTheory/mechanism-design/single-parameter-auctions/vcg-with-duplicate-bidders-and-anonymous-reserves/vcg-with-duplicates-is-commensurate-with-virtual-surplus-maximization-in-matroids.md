# VCG with duplicates is commensurate with virtual-surplus maximization in matroids

In a matroid environment with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ is regular, let $W'(v)$ be a measurable choice of a maximum-virtual-surplus basis of the original matroid restricted to the original bidders with $\varphi_i(v_i) \ge 0$. Then [VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md) is [commensurate](../vcg-with-monopoly-reserves/commensurate-mechanisms-earn-half-the-virtual-surplus.md) with $W'$ (read in the duplicated environment, where $W'$ depends only on the original bidders' values).

## Proof sketch

(C1): fix the original values $v$ and the duplicates other than $i'$. If $i \in W'$, then $\varphi_i(v_i) \ge 0$, and the pair's contribution, when one of them wins, is $\max\{\varphi_i(v_i), \varphi_i(v_{i'})\} \ge 0$, the winner being the higher value and hence, by regularity, the higher virtual value. If $i \notin W'$, the pair wins exactly when $\max\{v_i, v_{i'}\} \ge t$ for a threshold $t$: if $v_i \ge t$ the contribution is at least $\mathbb{E}[\varphi_i(v_{i'})] = a_i \ge 0$, and otherwise it is $\mathbb{E}[\varphi_i(v_{i'})\,\mathbf 1\{v_{i'} \ge t\}]$ $= t(1 - F_i(t)) \ge 0$. (C2) pointwise: almost surely the VCG winners $W$ form a basis of the duplicated matroid and $W'$ is independent in it; extend $W'$ by elements of $W$ to a basis $B'$, so $B' \setminus W = W' \setminus W$. A bijective exchange $f : B' \setminus W \to W \setminus B'$ makes $W \setminus \{f(i)\} \cup \{i\}$ independent, so $p_{f(i)} \ge v_i \ge \varphi_i(v_i)$, and the other payments are nonnegative.

## Depends on

- [Duplicated environments and VCG with duplicates](duplicated-environments-and-vcg-with-duplicates.md)
- [Commensurate mechanisms earn half the virtual surplus](../vcg-with-monopoly-reserves/commensurate-mechanisms-earn-half-the-virtual-surplus.md)
- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [Bijective exchange between independent sets of a matroid](../vcg-with-monopoly-reserves/bijective-exchange-between-independent-sets-of-a-matroid.md)
- [A VCG winner pays at least the value of a bidder it could be swapped for](../vcg-with-monopoly-reserves/a-vcg-winner-pays-at-least-the-value-of-a-bidder-it-could-be-swapped-for.md)
- [Myerson's lemma for single-parameter environments](../vcg-with-monopoly-reserves/myersons-lemma-for-single-parameter-environments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 4.2, Lemma 4.5 and its proof.
