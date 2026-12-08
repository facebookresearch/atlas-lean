# Commensurate mechanisms earn half the virtual surplus

In a [single-parameter environment](single-parameter-environments-and-vcg-with-reserves.md) with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$, let $M$ be a truthful, individually rational mechanism with measurable rules and integrable payments $p$ in which every winner pays at least the lowest value of its distribution, with winner set $W(v)$, and let $W'(v)$ be a measurable choice of feasible sets. Call $M$ *commensurate* with $W'$ if

(C1) $\mathbb{E}\big[\sum_{i \in W(v) \setminus W'(v)} \varphi_i(v_i)\big]$ $\ge 0$, and

(C2)

$$
\mathbb{E}\big[\sum_{i \in W(v) \setminus W'(v)} p_i(v)\big] \ge \mathbb{E}\big[\sum_{i \in W'(v) \setminus W(v)} \varphi_i(v_i)\big]
$$

.

If $M$ is commensurate with $W'$, then $2\,\mathbb{E}[M(v)]$ $\ge \mathbb{E}\big[\sum_{i \in W'(v)} \varphi_i(v_i)\big]$. In particular, if $W'(v)$ is the winner set of a mechanism $M'$ to which [Myerson's lemma](myersons-lemma-for-single-parameter-environments.md) applies with equality, then $2\,\mathbb{E}[M(v)] \ge \mathbb{E}[M'(v)]$.

## Proof sketch

By Myerson's lemma with equality and (C1), $\mathbb{E}[M] = \mathbb{E}[\sum_{W} \varphi_i]$ $\ge \mathbb{E}[\sum_{W \cap W'} \varphi_i]$. Since payments are nonnegative, (C2) gives $\mathbb{E}[M] \ge \mathbb{E}[\sum_{W \setminus W'} p_i]$ $\ge \mathbb{E}[\sum_{W' \setminus W} \varphi_i]$. Adding the two inequalities gives the claim.

## Depends on

- [Single-parameter environments and VCG with reserves](single-parameter-environments-and-vcg-with-reserves.md)
- [Myerson's lemma for single-parameter environments](myersons-lemma-for-single-parameter-environments.md)

## Proof depends on

- [Myerson's lemma for single-parameter environments](myersons-lemma-for-single-parameter-environments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 3.2, Definition 3.8 and Lemma 3.9 (stated there for two mechanisms).
