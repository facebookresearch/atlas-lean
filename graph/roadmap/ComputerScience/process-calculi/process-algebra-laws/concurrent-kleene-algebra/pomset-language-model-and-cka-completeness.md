# Pomset language model and CKA completeness

Downward-closed sets of finite series-parallel pomsets over an alphabet $\Sigma$ form the free concurrent Kleene algebra (for expressions with sequential iteration), establishing soundness and completeness of the CKA axioms with respect to pomset-language semantics.

A *pomset* (partially ordered multiset) over $\Sigma$ is an isomorphism class of finite labeled posets $(V, \le, \lambda : V \to \Sigma)$; *series-parallel* pomsets are generated from the empty pomset $1$ and singletons $a \in \Sigma$ by sequential composition $u; v$ (every event of $u$ precedes every event of $v$) and disjoint parallel composition $u \parallel v$. A pomset $u$ is *subsumed* by $v$ ($u \sqsubseteq v$) if $u$ arises from $v$ by adding ordering constraints while preserving labels.

Let $\llbracket e \rrbracket_{\downarrow}$ denote the downward closure under $\sqsubseteq$ of the series-parallel pomset language denoted by a CKA expression $e$ (built from $\Sigma, 0, 1, +, ;, \parallel, {}^*$). Then for any two expressions $e, f$:

$$\mathrm{CKA} \vdash e = f \iff \llbracket e \rrbracket_{\downarrow} = \llbracket f \rrbracket_{\downarrow},$$

and equivalence of CKA expressions is decidable (EXPSPACE-complete).

## Depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)

## Proof depends on

- [Concurrent Kleene algebra](concurrent-kleene-algebra.md)

## Sources

- T. Kappé, P. Brunet, A. Silva and F. Zanasi, "Concurrent Kleene Algebra: Free Model and Completeness", *Proceedings of ESOP 2018*, LNCS 10801, Springer, 2018, pp. 856–882, [DOI 10.1007/978-3-319-89884-1_30](https://doi.org/10.1007/978-3-319-89884-1_30), Theorem 1.1 and Section 6.
