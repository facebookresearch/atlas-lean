# Simultaneous soundness of generative ML elaboration

For the second-class ML module language with generative functors, the elaboration judgments satisfy a joint invariant: they produce well-kinded types, well-typed terms and well-typed coercions in $F_\omega$. In particular, the term produced for a module has its assigned semantic signature as its type (clause 5).

Let $\Gamma$ be a well-formed target context, possibly empty. The core language may refer back to modules through paths. Assume that for every additional core rule, the induction hypotheses for its premises suffice to establish the corresponding conclusion in clauses 1–3 below. This is the core-language hypothesis of the simultaneous induction.

Write $\leadsto$ for elaboration, $\le$ for subtyping with a coercion, and $\Omega$ for the kind of term types. All judgments below use $\Gamma$ unless another context is shown. The following hold simultaneously for all derivations:

1. If a core type $T$ elaborates at kind $\kappa$ to $U$, then $\Gamma\vdash U:\kappa$.
2. If a core expression $E$ elaborates at type $A$ to $e$, then $\Gamma\vdash e:A$.
3. If core subtyping $A\le A'\leadsto f$ holds and both types have kind $\Omega$, then $\Gamma\vdash f:A\to A'$.
4. A signature $S$ or declaration $D$ elaborating to $\Xi$ gives $\Gamma\vdash\Xi:\Omega$.
5. For a module $M$ the implication is

    $$
    \Gamma\vdash M:\Xi\leadsto e\quad\Longrightarrow\quad\Gamma\vdash e:\Xi.
    $$

    The same implication holds for a binding and for a path, using the path judgment and its concrete signature in the latter case.
6. If signature subtyping $\Xi\le\Xi'\leadsto f$ holds and both signatures have kind $\Omega$, then $\Gamma\vdash f:\Xi\to\Xi'$.
7. Suppose matching $\Sigma\le\exists\bar\alpha.\Sigma'\uparrow\bar U\leadsto f$ holds, $\Gamma\vdash\Sigma:\Omega$ and $\Gamma,\bar\alpha\vdash\Sigma':\Omega$. Each witness $U_i$ has the kind of $\alpha_i$ in the sense that $\Gamma\vdash U_i:\kappa_{\alpha_i}$, and

    $$
    \Gamma\vdash f:\Sigma\to\Sigma'[\bar U/\bar\alpha].
    $$

    The substitution is simultaneous. For an empty list the witness condition is vacuous and the substitution changes nothing.

Every use of substitution, as in matching (`U-match`), type refinement (`S-where-typ`), `M-app` and `U-funct`, includes taking the $\beta\eta$ normal form afterwards.

## Depends on

- [Syntax of ML modules with generative functors](generative-ml-module-syntax.md)
- [Target typing for ML module elaboration](ml-module-target-typing.md)
- [Semantic signatures for generative ML modules](generative-ml-semantic-signatures.md)
- [Elaboration judgments for generative ML modules](generative-ml-elaboration-judgments.md)

## Proof depends on

- [Validity of target judgments for ML modules](ml-module-target-validity.md)
- [Weakening of target judgments for ML modules](ml-module-target-weakening.md)
- [Kinding under parallel type substitution for ML modules](ml-module-target-type-substitution.md) for the substituted types in `U-match`, `S-where-typ`, `M-app` and `U-funct`.
- [Kinding is preserved by βη-reduction for ML modules](ml-module-target-reduction-kinding.md) for the normal forms taken after each of these substitutions.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView: §1, p. 4 (language fragment), §3, Lemma 3.9(1), p. 11 (substitution), §4, Fig. 8 (judgments), pp. 14–15 (normalization after substitution), Figs. 11 and 13 (`S-where-typ` and `U-match`), §5, p. 26 (core hypothesis), §5.1, Theorem 5.1(1–7), p. 26 (simultaneous conclusions), and proof, case B-seq, p. 27 (validity and weakening).
- A. Rossberg, C. V. Russo and D. Dreyer, *F-ing modules*, *Journal of Functional Programming* 24(5), 2014, pp. 529–607 (not read; unverified).
