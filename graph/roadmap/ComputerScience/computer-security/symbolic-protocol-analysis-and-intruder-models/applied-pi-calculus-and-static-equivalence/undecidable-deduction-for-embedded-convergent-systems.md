# Deduction modulo homeomorphic-embedded convergent rewrite systems is undecidable

Intruder deduction is undecidable for convergent term rewrite systems in which every right-hand side is homeomorphically embedded in its left-hand side, a class that contains theories that are not subterm convergent, such as that of blind signatures.

**Setting.** A term rewrite system $R$ over a signature $\Sigma$ is *convergent* if it is terminating and confluent. The *homeomorphic embedding* $\trianglerighteq_{\mathrm{emb}}$ is the least relation on terms with $x \trianglerighteq_{\mathrm{emb}} x$ for variables, $f(s_1, \dots, s_n) \trianglerighteq_{\mathrm{emb}} f(t_1, \dots, t_n)$ if $s_i \trianglerighteq_{\mathrm{emb}} t_i$ for all $i$, and $f(s_1, \dots, s_n) \trianglerighteq_{\mathrm{emb}} t$ if $s_i \trianglerighteq_{\mathrm{emb}} t$ for some $i$; equivalently, it is the reflexive transitive closure of the rewrite relation of $\{ f(x_1, \dots, x_n) \to x_i \}$. $R$ is *homeomorphic-embedded* if $l \trianglerighteq_{\mathrm{emb}} r$ for every rule $l \to r$. The signature contains a countable set of free constants, including the names. For a frame $\phi = \nu\tilde{n}.\sigma$ ($\sigma$ a substitution with ground range, $\tilde{n}$ a finite set of names) and a ground term $t$, $t$ is *deduced* from $\phi$ modulo $R$, written $\phi \vdash_R t$, if $\zeta\sigma =_R t$ for some term $\zeta$ (a recipe) with variables in the domain of $\sigma$ and containing no name of $\tilde{n}$; here $=_R$ is the equational theory defined by the rules of $R$.

An instance is a triple $(R, \phi, t)$, where $R$ is a finite set of rules over finitely many function symbols and the free constants. Instances are coded by natural numbers through a coding computable in both directions.

**Theorem (Bunch, Dwyer Satterfield, Erbatur, Marshall and Ringeissen).** There is no function $g : \mathbb{N} \to \mathbb{N}$ computed by a multi-stack machine such that, for every instance $(R, \phi, t)$ in which $R$ is homeomorphic-embedded and convergent, $g$ sends the code of the instance to $1$ if and only if $\phi \vdash_R t$.

Convergence and homeomorphic embedding are promises on the input: $g$ is not required to recognize them, and its values on other instances are not constrained. Without the promise the problem is still undecidable, since a decider for all instances would in particular be correct on the promised ones.

## Remarks

The source's claims beyond the statement above. The source derives the same undecidability for its larger class of graph-embedded convergent systems (Bunch et al., Corollary 4.3, p. 15:14) (not read; unverified). It also shows that deduction and static equivalence are decidable for its contracting convergent systems, a class of graph-embedded systems that contains systems which are not subterm convergent (Bunch et al., Definition 5.5, Example 5.7 and Corollary 5.19, pp. 15:15–15:19) (not read; unverified). For convergent subterm theories deduction is decidable in polynomial time: see [deduction and static equivalence are polynomial for convergent subterm theories](deduction-and-static-equivalence-for-convergent-subterm-theories.md).

## Depends on

- [Frames and static equivalence](frames-and-static-equivalence.md)
- [Equational theories and convergent subterm theories](equational-theories-and-convergent-subterm-theories.md)
- [Term rewriting systems](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md): the problem reduced to deduction
- [The block-and-unlock rewrite system for binary word pairs](block-and-unlock-rewrite-system.md): for a list of $n \ge 1$ pairs of nonempty binary words, the system $R$, computable from the list
- [The block-and-unlock system is homeomorphic-embedded and convergent](block-and-unlock-system-converges.md): $R$ satisfies the promise
- [A correspondence solution with both prescribed suffixes gives a deduction](prescribed-suffixes-give-deduction.md): used for the two frames with $\alpha_0 = \beta_0 = a$ and with $\alpha_0 = \beta_0 = b$
- [A deduction in the block-and-unlock frame gives a correspondence solution](deduction-gives-a-correspondence-solution.md): the converse, for the same two frames

## Expansion

A good expansion:

- checks the theorem against Lemma 4.1 and the problem statement at the start of Section 4 of the source, pp. 15:12–15:13, and the homeomorphic embedding against Definition 2.2, p. 15:5;
- fixes the coding of instances, and shows that the system, the two frames and the target are computable from the list of word pairs;
- states the reduction with two deduction queries for one list of word pairs, with one frame for each of the letters $a$ and $b$, used as both prescribed words, and with the same target: the list has a nonempty correspondence solution if and only if the target is deducible from at least one of the two frames.

## Sources

- Carter Bunch, Saraid Dwyer Satterfield, Serdar Erbatur, Andrew M. Marshall and Christophe Ringeissen, "Knowledge Problems in Protocol Analysis: Extending the Notion of Subterm Convergent", Logical Methods in Computer Science 22(2), Article 15, 2026, <https://doi.org/10.46298/lmcs-22(2:15)2026>; the problem statement at the start of Section 4 and Lemma 4.1, pp. 15:12–15:13 (the theorem), Definition 2.2, p. 15:5 (homeomorphic embedding) and Example 2.3, p. 15:5 (blind signatures) of arXiv:2401.17226v5, <https://arxiv.org/abs/2401.17226v5> (not read; unverified). The reduction used here takes two deduction queries per instance, with the converse on the page linked above, which is derived here with its proof in the commit message.
