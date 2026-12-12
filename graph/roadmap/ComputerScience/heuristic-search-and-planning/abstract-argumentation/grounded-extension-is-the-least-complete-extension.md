# The grounded extension is the least complete extension

Skeptical acceptance is a fixed-point construction: start from the unattacked arguments, add everything they defend, and repeat. The characteristic function of a framework is monotone, its least fixed point is the grounded extension, and the fixed points that are conflict-free, the complete extensions, sit between the grounded extension and the preferred ones.

**Definitions.** The *characteristic function* of $\mathrm{AF}=(\mathrm{AR},\mathit{attacks})$ is $F_{\mathrm{AF}}:2^{\mathrm{AR}}\to2^{\mathrm{AR}}$, $F_{\mathrm{AF}}(S)=\{A : A \text{ is acceptable with respect to } S\}$. The *grounded extension* $\mathrm{GE}_{\mathrm{AF}}$ is the least fixed point of $F_{\mathrm{AF}}$. An admissible set $S$ is a *complete extension* if every argument acceptable with respect to $S$ belongs to $S$.

**Theorem.**

1. A conflict-free set $S$ is admissible iff $S\subseteq F_{\mathrm{AF}}(S)$, and $F_{\mathrm{AF}}$ is monotone with respect to inclusion; hence its least fixed point exists.
2. A conflict-free set $E$ is a complete extension iff $E=F_{\mathrm{AF}}(E)$.
3. Every preferred extension is a complete extension, but not conversely.
4. The grounded extension is the least complete extension.
5. The complete extensions form a complete semilattice under inclusion: every nonempty family has a greatest lower bound and every increasing sequence has a least upper bound.
6. If $\mathrm{AF}$ is *finitary* (every argument has only finitely many attackers), then $F_{\mathrm{AF}}$ is $\omega$-continuous.
7. If $\mathrm{AF}$ is *well-founded* (there is no infinite sequence $A_0,A_1,\dots$ with $A_{i+1}$ attacking $A_i$ for all $i$), then it has exactly one complete extension, which is grounded, preferred and stable.

**Examples and limits.**

- In the exchange $i_1\leftrightarrow a\leftarrow i_2$: $F(\emptyset)=\{i_2\}$, $F^2(\emptyset)=\{i_1,i_2\}=F^3(\emptyset)$, so the grounded extension is $\{i_1,i_2\}$, which is also the only preferred extension.
- In the Nixon diamond the grounded extension is $\emptyset$, which is complete but not preferred.
- In general the intersection of all preferred extensions need not equal the grounded extension, and $F_{\mathrm{AF}}$ need not be continuous when arguments have infinitely many attackers.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Every argumentation framework has a preferred extension](argumentation-frameworks-have-preferred-extensions.md)
- [Stable extensions are preferred extensions](stable-extensions-are-preferred-extensions.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [Least fixed point of a monotone map](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Every argumentation framework has a preferred extension](argumentation-frameworks-have-preferred-extensions.md)
- [Stable extensions are preferred extensions](stable-extensions-are-preferred-extensions.md)
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattice.md)
- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Expansion

The least fixed point of the monotone map $F_{\mathrm{AF}}$ on the complete lattice of subsets of $\mathrm{AR}$ exists by the Knaster–Tarski theorem, whose pages are listed above; with them, parts 1, 2 and 4 follow as in the source. A good expansion splits this seven-part node into pages of its own: the characteristic function and its monotonicity (part 1), the fixed-point characterization of complete extensions (part 2), preferred extensions are complete (part 3), the grounded extension is the least complete extension (part 4), the complete semilattice of complete extensions (part 5), $\omega$-continuity for finitary frameworks (part 6), and well-founded frameworks (part 7).

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2.2: Definition 16 (characteristic function), Lemma 18, Lemma 19, Definition 20 (grounded extension), Examples 21 and 22, Definition 23 (complete extension), Lemma 24, Theorem 25 and its footnote (complete semilattice), Remark 26, Definition 27 and Lemma 28 (finitary frameworks); §2.3: Definition 29 and Theorem 30 (well-founded frameworks).
