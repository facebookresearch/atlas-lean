# Two-variable quantified modal logics with expanding domains are undecidable

Fix a propositional modal logic $L$. If **some** Kripke frame validating $L$ contains a world with infinitely many distinct successors, then membership in the two-variable fragment of $\mathbf Q^eL$ is undecidable.

Here $\mathbf Q^eL$ denotes a **semantic** logic. A frame for $L$ is a nonempty frame $(W,R)$ validating every formula of $L$ at every world under every propositional valuation. An expanding-domain predicate model on such a frame has a common set of individuals $A$, local domains $D(w)\subseteq A$ with $D(w)\subseteq D(v)$ when $wRv$, and a world-dependent interpretation of each predicate. There is no requirement that predicate interpretations grow with the domains. Under an assignment $a$, $\Box\varphi$ at $w$ tests $\varphi$ at every successor with the **same** assignment; $\forall x\,\varphi$ tests the assignments obtained by varying $a(x)$ over $D(w)$. A formula is in $\mathbf Q^eL$ when it is true in every such model, at every world and under every assignment into the local domain. This is not a claim about membership in a particular deductive calculus.

The inputs are finite formulas using only the individual-variable names $x,y$ (free or bound, with rebinding allowed). Atoms apply predicate symbols of arbitrary finite arity to variables. There are no individual constants, function symbols or equality; the primitive connectives and binders are $\wedge,\neg,\Box,\forall$. Undecidability means that no total algorithm on formula encodings decides this membership predicate for the fixed $L$. The infinite-successor hypothesis concerns one frame; the validity judgment ranges over **all** frames for $L$.

## Remarks

The library also defines [validity over a class of nonempty frames](https://github.com/facebookresearch/atlas-lean/blob/17bb84f5edf696d98f246513e7efdd4f8b10523a/CSLibExt/Logics/Modal/Quantified.lean#L231-L245), with explicit universes for the worlds and individual carriers. This is distinct from its [quantified derivability judgment](https://github.com/facebookresearch/atlas-lean/blob/17bb84f5edf696d98f246513e7efdd4f8b10523a/CSLibExt/Logics/Modal/Quantified.lean#L275-L289). Neither definition proves this undecidability theorem.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](quantified-modal-logic-ql.md) (the predicate syntax, not derivability in that calculus)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/wang-tiles/part-02/the-tiling-problem-is-undecidable.md)

## Expansion

The proof maps a finite tile set $T$ effectively to a two-variable sentence $\chi_T$. It is satisfiable in some expanding-domain model on a frame for $L$ exactly when $T$ tiles $\mathbb N\times\mathbb N$. Since satisfiability of $\chi_T$ is equivalent to nonvalidity of $\neg\chi_T$, a decider for validity would decide whether $T$ tiles $\mathbb N\times\mathbb N$. This quadrant problem is equivalent to the tiling problem for the plane, since by compactness both hold exactly when every finite square can be tiled, so the linked undecidability of plane tiling applies. In the direction from a tiling to a model, the proof uses the frame from the hypothesis and assigns $D(w)=\mathbb N\times\mathbb N$ at every world. The separate [monadic result](monadic-two-variable-undecidability-on-partitioned-frames.md) requires a stronger frame hypothesis because its input cannot use binary predicate symbols.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, [*Undecidability of first-order intuitionistic and modal logics with two variables*](https://kuag19.github.io/homepage/expfo.pdf), *Bulletin of Symbolic Logic* 11(3), 428–438 (2005), §3, authors’ copy pp. 5–6 (syntax, models, assignments and validity), Theorem 2 and its proof, pp. 6–7.
