# Deduction modulo homeomorphic-embedded convergent rewrite systems is undecidable

Intruder deduction is undecidable for convergent term rewrite systems in which every right-hand side is homeomorphically embedded in its left-hand side, a class that includes theories beyond subterm convergent ones, such as blind signatures.

For subterm convergent theories deduction is decidable, as a special case of Abadi and Cortier's decidability of deduction in locally stable systems (Theorem 2.8 of the source); Abadi and Cortier also give a polynomial bound for convergent subterm theories: [deduction and static equivalence are polynomial for convergent subterm theories](deduction-and-static-equivalence-for-convergent-subterm-theories.md).

**Setting.** A term rewrite system $R$ over a signature $\Sigma$ is *convergent* if it is terminating and confluent. The *homeomorphic embedding* $\trianglerighteq_{\mathrm{emb}}$ is the least relation on terms with $x \trianglerighteq_{\mathrm{emb}} x$ for variables, $f(s_1, \dots, s_n) \trianglerighteq_{\mathrm{emb}} f(t_1, \dots, t_n)$ if $s_i \trianglerighteq_{\mathrm{emb}} t_i$ for all $i$, and $f(s_1, \dots, s_n) \trianglerighteq_{\mathrm{emb}} t$ if $s_i \trianglerighteq_{\mathrm{emb}} t$ for some $i$; equivalently, it is the reflexive transitive closure of the rewrite relation of $\{ f(x_1, \dots, x_n) \to x_i \}$. $R$ is *homeomorphic-embedded* if $l \trianglerighteq_{\mathrm{emb}} r$ for every rule $l \to r$. The signature contains a countable set of free constants, including the names. For a frame $\phi = \nu\tilde{n}.\sigma$ ($\sigma$ a substitution with ground range, $\tilde{n}$ a finite set of names) and a ground term $t$, $t$ is *deduced* from $\phi$ modulo $R$, written $\phi \vdash_R t$, if $\zeta\sigma =_R t$ for some term $\zeta$ (a recipe) containing no name of $\tilde{n}$.

**Theorem (Bunch, Dwyer Satterfield, Erbatur, Marshall and Ringeissen).** The following problem is undecidable: given a homeomorphic-embedded convergent term rewrite system $R$ (a finite set of rules over finitely many function symbols, part of the input), a frame $\phi$ and a ground term $t$, does $\phi \vdash_R t$ hold? Convergence is a promise on the input; the systems built in Section 4, which reduce the Post correspondence problem with nonempty words (see the expansion), are convergent and homeomorphic-embedded (Lemma 4.1).

The paper derives the same undecidability for its larger class of graph-embedded convergent systems, and shows that deduction and static equivalence are decidable for its contracting convergent systems, a locally stable subclass of the graph-embedded ones that goes beyond subterm convergent systems. Abadi and Cortier had earlier proved deduction and static equivalence undecidable in general, also by a reduction from the Post correspondence problem; their rewrite system is not graph-embedded.

## Depends on

- [Frames and static equivalence](frames-and-static-equivalence.md)
- [Equational theories and convergent subterm theories](equational-theories-and-convergent-subterm-theories.md)
- [Term rewriting systems](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable over the binary alphabet](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [The block-and-unlock rewrite system for binary word pairs](block-and-unlock-rewrite-system.md)
- [The block-and-unlock system is homeomorphic-embedded and convergent](block-and-unlock-system-converges.md)
- [A correspondence solution with both prescribed suffixes gives a deduction](prescribed-suffixes-give-deduction.md)

## Expansion

Section 4 uses a prescribed-suffix variant of binary Post correspondence: a nonempty sequence of indices must give equal concatenations with suffix $\alpha_0$ on the first side and suffix $\beta_0$ on the second. This is not the variant that requires the first domino to occur first. Ordinary PCP on nonempty binary domino words reduces to the prescribed-suffix variant by taking both suffixes empty.

The [block-and-unlock construction](block-and-unlock-rewrite-system.md) encodes the words as unary applications. The [class-membership lemma](block-and-unlock-system-converges.md) gives convergence and homeomorphic embedding. The [forward implication](prescribed-suffixes-give-deduction.md) gives deduction from a solution satisfying both suffix requirements, using the frame $\nu\{c,e\}.\{x\mapsto\widetilde{\alpha}_0(c),\ y\mapsto\widetilde{\beta}_0(c),\ z\mapsto\mathit{locked}(\mathit{unlocked}(e))\}$ and target $f(c,d,c,\mathit{unlocked}(e))$.

The converse asserted in Lemma 4.1 fails for that variant: the first and third arguments can use the same frame entry. For $\alpha_0=a$, $\beta_0=b$, and the single pair $(a,a)$, the recipe $f(x,g_1(d),x,z)$ reaches the target even though no common word ends in $b$. If $\alpha_0$ is empty, $f(x,d,x,z)$ reaches the target regardless of the pairs; if $\beta_0$ is empty, $f(y,d,y,z)$ does the same.

For arbitrary nonempty suffixes, the weaker characterization is that deduction corresponds to a nonempty correspondence sequence whose common word ends in at least one of $\alpha_0,\beta_0$. The forward construction for that characterization can use the same matching frame entry in both arguments. The linked pages do not establish this general equivalence, and the reduction below needs only the equal-suffix cases.

Use the same block-and-unlock system and target for two deduction queries, with $\alpha_0=\beta_0=a$ in one frame and $\alpha_0=\beta_0=b$ in the other. Every nonempty PCP solution has a common word ending in one of those letters, so it satisfies both suffix requirements in the corresponding query. The forward implication therefore gives deduction in at least one query. Within each frame, $x$ and $y$ have the same image, so using a frame entry twice cannot distinguish the two suffix requirements.

To complete the reduction, prove that if either query succeeds, the given domino pairs have a nonempty PCP solution. This converse for equal single-letter suffixes must account for arbitrary recipes: the root unlock step requires equal first and third arguments, and the subsequent root block steps strip the word pairs in the order recorded by the $g_i$ symbols. Once the converse is established, a deduction decider would decide PCP by accepting exactly when at least one query succeeds. The other remaining prerequisite is a page establishing undecidability of binary PCP when both words in every pair are nonempty.

## Sources

- Carter Bunch, Saraid Dwyer Satterfield, Serdar Erbatur, Andrew M. Marshall and Christophe Ringeissen, "Knowledge Problems in Protocol Analysis: Extending the Notion of Subterm Convergent", Logical Methods in Computer Science 22(2), Article 15, 2026, <https://doi.org/10.46298/lmcs-22(2:15)2026>; Lemma 4.1 (main statement), Corollary 4.3 (graph-embedded systems), Remark 4.4, Definition 2.2 (homeomorphic embedding), Theorem 2.8 and the problem statement at the start of Section 4 of arXiv:2401.17226v5, <https://arxiv.org/abs/2401.17226v5>.
