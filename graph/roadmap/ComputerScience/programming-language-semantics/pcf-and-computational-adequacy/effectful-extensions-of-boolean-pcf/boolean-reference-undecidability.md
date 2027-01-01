# Undecidability of failure reachability with Boolean references

No multi-stack machine decides failure reachability for call-by-value Boolean PCF with dynamically allocated Boolean references. That is, there is no total function $f : \mathbb N \to \mathbb N$ computed by such a machine for which, for every closed source program $M$ of type $\mathbf{unit}$ or $\mathbf{bool}$,

$$
f(\operatorname{code}(M)) = 1 \quad\Longleftrightarrow\quad
(M,\varnothing) \longrightarrow^* (\mathbf{fail},s) \text{ for some store } s .
$$

Here $\operatorname{code}$ is the fixed input encoding of the reachability problem. Outside the program codes the output is unrestricted.

The language allows recursion and higher-order functions without a bound on the order of function types. The sole reference type is $\mathbf{bool}\ \mathbf{ref}$: the cells hold neither functions nor other references.

## Depends on

- [Expressions of Boolean PCF with Boolean references](boolean-reference-expressions.md)
- [Typing of Boolean PCF with Boolean references](boolean-reference-typing.md)
- [Store reduction for Boolean PCF with Boolean references](boolean-reference-reduction.md)
- [Failure reachability for Boolean PCF with Boolean references](boolean-reference-reachability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of reachability with symbol generation](symbol-generation/undecidability-of-symbol-generation-reachability.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Kobayashi's encoding in §3.4 represents $\mathbf{sym}$ by $\mathbf{bool}\ \mathbf{ref}$ and $\mathbf{gensym}()$ by $\mathbf{ref}\ \mathbf{true}$. For symbol variables $x,y$, it replaces $x=y$ by

$$
(x := \mathbf{false});\ (y := \mathbf{true});\ {!x} .
$$

Here the semicolons sequence the operations from left to right. The final read tests whether $x$ and $y$ name the same cell (§3.4, p. 10).

The remaining step is to verify a computable mapping reduction on program codes. For a comparison of arbitrary expressions, the convention here is to bind their translated results once each, left to right, to fresh variables before applying this test. The other Boolean PCF constructs translate componentwise. Show that the translation takes closed programs of base type to closed programs of the same type and that the original reaches $\mathbf{fail}$ if and only if its translation does, starting with an empty store.

Both directions must account for different freshness conditions. In $E[\mathbf{gensym}()]$ the new label need only be absent from the current evaluation context $E$ (§3.3, p. 9). In the linked store reduction, allocation requires a location outside the entire store domain, even when some cells are no longer mentioned by the expression.

## Remarks

The source's claims beyond the statement above. Kobayashi also describes the reverse encoding, threading a map from symbols to contents through the computation (§3.4, Remark 3.4, p. 10). A separate type system restricts how references and closures may be used. Its Boolean fragment admits a translation to pure Boolean PCF. Corollary 4.2 gives decidability of failure reachability for its terms $M$ with $\epsilon \vdash M : b \dashv \epsilon$ for a base type $b$, that is, typed with empty pre- and post-type environments (§§4.2–4.3, pp. 12–19, Theorem 4.1 and Corollary 4.2). The abstract, p. 1, reports that the author knew of no earlier nontrivial decidable fragment allowing recursive higher-order functions to capture cells.

## Sources

- Naoki Kobayashi, [*On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*](https://arxiv.org/abs/2411.06086v2), arXiv:2411.06086v2 (2025), §2.1, p. 3 (sequencing and Definition 2.1), §3.3, pp. 8–9 (symbol comparison contexts and Theorem 3.2), §3.4, pp. 9–10 (encoding and Theorem 3.3). The machine and coding conventions are those of the linked definitions. The arXiv listing (read 20 December 2026) states the paper was published as [*Proc. ACM Program. Lang.* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
- For the call-by-name predecessors, Kobayashi (§1, p. 2, footnote 4, and §5, p. 24) credits Jones and Muchnick, reference 12, Theorem 3 (not read; unverified), and Ong, reference 31, Lemma 39 (not read; unverified). For the idea of testing equality by mutation, Kobayashi (§3.4, p. 10, footnote 9) cites Pitts and Stark, reference 35 (not read; unverified).
