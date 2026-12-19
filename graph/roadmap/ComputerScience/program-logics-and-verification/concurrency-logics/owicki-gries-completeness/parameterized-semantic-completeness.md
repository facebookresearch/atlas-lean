# Semantic completeness for parameterized parallel programs

Let $B(n)=\Vert_{i=1}^n S(i,n)$ be the family of nonempty parallel blocks of a component scheme $S$. Let $P(n)$ and $Q(n)$ be arbitrary sets of states of $B(n)$ for each $n\ge 1$.

**Prensa Nieto's semantic completeness claim.** With sets of states as assertions and with reduction for auxiliary variables, the parameterized Owicki–Gries system satisfies

$$
\models_{\mathcal F}\{P(n)\}\ B(n)\ \{Q(n)\}
\quad\Longrightarrow\quad
\vdash_{\mathcal F}\{P(n)\}\ B(n)\ \{Q(n)\}.
$$

The conclusion calls for one proof for all sizes, with a single component outline whose assertions can depend on both the component index and the size. It does not ask for formulas of elementary arithmetic defining those sets.

## Depends on

- [Instantiation of a parameterized parallel program](parameterized-parallel-programs.md)
- [Validity of parameterized parallel triples](parameterized-triple-validity.md)
- [Proof outlines for parameterized components](parameterized-component-outlines.md)
- [The parameterized Owicki–Gries rule](parameterized-parallel-rule.md)
- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)

## Proof depends on

- [Reachability annotations give interference-free proof outlines](reachability-annotations-are-interference-free.md)
- [A uniform proof outline from concrete reachability outlines](uniform-reachability-outlines.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Expansion

- Supply the four concrete outline properties used in §3.2 for each instantiated block, including array updates on sequence codes and the history operations of §3.1.
- For interference and the common exit, justify simultaneous reachability of the required component positions when separate executions have the same history code and store. Account for successful waits with body $\mathbf{skip}$, which leave no history record here, unlike the awaits in Apt's construction.
- From the initialized uniform derivation, apply reduction with both boundary assertions independent of the fresh history variable $z$. Delete the history assignments and unwrap only the resulting true-guarded single assignments introduced by instrumentation.

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), [FMPPTA at IPDPS 2001](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Pub3.html), author copy ([PostScript](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz) or DVI), §2.2, pp. 3–4 (coded arrays), §3, pp. 4–5 (claim, uniformity and reduction), §§3.1–3.2, pp. 5–6 (instrumentation and appeal to the fixed-size construction), §4, p. 6 (separate expressibility question). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), §2, p. 222 (reduction), §4, pp. 224–225 (recording every await and the Merging Lemma for that construction).
