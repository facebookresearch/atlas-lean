# Van Horn–Mairson: k-CFA is EXPTIME-complete

For every fixed $k \ge 1$, deciding whether a given abstract closure flows to a given label and contour in the least $k$-CFA cache is EXPTIME-complete; the exponential comes from closures, whose environments map free variables to contours.

**Theorem (Van Horn and Mairson, 2008).** Let terms be untyped $\lambda$-terms in which every subterm carries a label, let a contour be a string of at most $k$ application labels, and let $[\delta \ell]_k$ be the rightmost $k$ labels of $\delta \ell$. An abstract closure is a pair $\langle \lambda x. e, ce \rangle$ with $ce$ a contour environment, a finite map from the free variables of $\lambda x. e$ to contours. A cache $\hat{C}$ maps each pair (label or variable, contour) to a set of abstract closures, and $\hat{C} \models^{ce}_{\delta} e$ is the $k$-CFA acceptability relation:

$$
\begin{aligned}
\hat{C} \models^{ce}_{\delta} x^{\ell} &\iff \hat{C}(x, ce(x)) \subseteq \hat{C}(\ell, \delta), \\
\hat{C} \models^{ce}_{\delta} (\lambda x. e)^{\ell} &\iff \langle \lambda x. e, ce \restriction \mathrm{fv}(\lambda x. e) \rangle \in \hat{C}(\ell, \delta), \\
\hat{C} \models^{ce}_{\delta} (t^{\ell_1} t^{\ell_2})^{\ell} &\iff \hat{C} \models^{ce}_{\delta} t^{\ell_1} \wedge \hat{C} \models^{ce}_{\delta} t^{\ell_2} \wedge \forall \langle \lambda x. t^{\ell_0}, ce' \rangle \in \hat{C}(\ell_1, \delta).\; \hat{C}(\ell_2, \delta) \subseteq \hat{C}(x, \delta') \wedge \hat{C} \models^{ce'[x \mapsto \delta']}_{\delta'} t^{\ell_0} \wedge \hat{C}(\ell_0, \delta') \subseteq \hat{C}(\ell, \delta),
\end{aligned}
$$

where $\delta' = [\delta \ell]_k$, the relation is read as the greatest fixed point of these clauses, and the $k$-CFA of a closed labelled term $e$ is the least cache $\hat{C}$ with $\hat{C} \models^{\emptyset}_{\epsilon} e$. The *control flow problem* for $k$-CFA takes a closed labelled term $e$, an abstract closure $v$ and a pair $(\ell, \delta)$ and asks whether $v \in \hat{C}(\ell, \delta)$ in the $k$-CFA of $e$. For every fixed $k \ge 1$ this problem is complete for deterministic exponential time. Hardness is by a logarithmic-space reduction: for every deterministic Turing machine $M$ that halts on inputs of length $n$ within $2^{p(n)}$ steps, $p$ a polynomial, and every input $w$, one computes in logarithmic space a closed labelled term $e$ and a label $\ell$ such that the closure coding True is in $\hat{C}(\ell, \delta)$ for the contour $\delta$ fixed by the construction if and only if $M$ accepts $w$.

## Expansion

Membership: for a term of size $n$ there are at most $1 + n + \dots + n^k$ contours, which is polynomial for fixed $k$. The exponential domain is the set of abstract closures, since a contour environment assigns a contour to each of up to $n$ free variables, giving at most $n \cdot (n^{k+1})^{n} = 2^{O(n \log n)}$ closures for fixed $k$. The least cache is computed by monotone iteration over a lattice whose height is bounded by the number of (label or variable, contour, closure) triples, hence in exponential time.

Hardness uses approximation, not exactness. A tuple $\lambda w. w z_1 \cdots z_N$ evaluated under exponentially many bindings of $z_1, \dots, z_N$ to the codes of $0$ and $1$, always in the same contour (padding by identity applications makes the contour coincide), yields exponentially many distinct closures in a single cache entry. Each closure codes a fact "at time $T$ the machine is in state $S$ with head at $H$ and cell $C$ holding $b$". The transition function is a binary Boolean function on pairs of such tuples, built from the linear Boolean gadgets of the 0-CFA lower bound, and is iterated to a fixed point of the analysis. Because the analysis lets the two occurrences of a non-linearly used variable range independently over its cached values, it combines arbitrary pairs of facts, which is the source of computing power beyond evaluation. The source also proves that $k$-CFA restricted to terms on which it is exact (no contour is ever truncated) is only PTIME-complete.

Key unstated prerequisites needed before this node is ready for formalization:

- The labelled term syntax, contours, contour environments, abstract closures and the $k$-CFA acceptability relation above, with existence of the least acceptable cache.
- The counting bound on closures and the monotone iteration giving membership in deterministic exponential time.
- The tuple-generation gadget, the coding of machine facts as closures, the three-rule binary transition function and the iterator, with the logarithmic-space construction of the reduction.
- The linear Boolean gadgets and the exactness of the analysis on linear terms, used to compute the transition function inside the analysis.

## Depends on

- [Labelled λ-terms](tm.md)

## Proof depends on

- [Labelled λ-terms](tm.md)
- [Van Horn–Mairson: 0-CFA is PTIME-complete](0-cfa-is-ptime-complete.md)

## Sources

- D. Van Horn and H. G. Mairson, "Deciding kCFA is complete for EXPTIME", *Proceedings of the 13th ACM SIGPLAN International Conference on Functional Programming (ICFP 2008)*, 275–282, [https://doi.org/10.1145/1411204.1411243](https://doi.org/10.1145/1411204.1411243) (Section 2.2 for the acceptability relation, Section 2.3 for the control flow problem, Lemma 2 and Theorem 2 in Section 5 for the reduction and EXPTIME-completeness, Proposition 1 for exact $k$-CFA).
