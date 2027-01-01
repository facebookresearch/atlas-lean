# A deduction in the block-and-unlock frame gives a correspondence solution

If the target of the block-and-unlock construction is deducible from its frame, and both prescribed words in the frame are nonempty, then the given pairs of binary words have a nonempty correspondence solution.

Let $R$ be the [block-and-unlock system](block-and-unlock-rewrite-system.md) for $n \ge 1$ pairs $(\alpha_i, \beta_i)$ of nonempty words over $\{a, b\}$, with the notation $\widetilde{w}(t)$ of that page. Fix **nonempty** binary words $\alpha_0, \beta_0$ and distinct free constants $c, d, e$, with $c$ and $e$ names. For distinct variables $x, y, z$, let

$$\sigma = \{x \mapsto \widetilde{\alpha}_0(c),\ y \mapsto \widetilde{\beta}_0(c),\ z \mapsto \mathit{locked}(\mathit{unlocked}(e))\}$$

and $\phi = \nu\{c, e\}.\sigma$. Suppose that $f(c, d, c, \mathit{unlocked}(e))$ is deducible from $\phi$ modulo $R$: there is a term $\zeta$ containing neither $c$ nor $e$, with variables among $x, y, z$, such that $\zeta\sigma$ and $f(c, d, c, \mathit{unlocked}(e))$ are equal in the equational theory defined by the rules of $R$. Then there are an integer $k \ge 1$ and indices $1 \le i_1, \dots, i_k \le n$ such that

$$\alpha_{i_1} \alpha_{i_2} \cdots \alpha_{i_k} = \beta_{i_1} \beta_{i_2} \cdots \beta_{i_k}.$$

The conclusion does not say that this common word ends in $\alpha_0$ or in $\beta_0$.

## Expansion

The steps of the proof have pages, listed last under the proof prerequisites. It remains to compare the statement with the proof of the lemma cited below.

## Depends on

- [The block-and-unlock rewrite system for binary word pairs](block-and-unlock-rewrite-system.md)
- [Frames and static equivalence](frames-and-static-equivalence.md): deducibility from a frame
- [Equational theories and convergent subterm theories](equational-theories-and-convergent-subterm-theories.md): the equational theory defined by a set of equations

## Proof depends on

- [The block-and-unlock system is homeomorphic-embedded and convergent](block-and-unlock-system-converges.md): convergence
- [The Church–Rosser property is equivalent to confluence](../../../../Logic/first-order-logic/term-rewriting/church-rosser-property-and-confluence.md): two terms that are equal modulo the rules have a common reduct, so that $\zeta\sigma$ rewrites to the target, which is in normal form
- [Block-and-unlock steps keep the root symbol and the outer word of a term](rewriting-keeps-the-outer-word.md)
- [A recipe for the block-and-unlock target has exactly one unlock step at the root](one-unlock-step-at-the-root.md)
- [The block steps at the root spell the two concatenations](block-steps-at-the-root-spell-the-two-words.md)

## Sources

The main result is derived here, and the proof is in the commit message. The rewrite system, the frame and the target are those of the following work:

- Carter Bunch, Saraid Dwyer Satterfield, Serdar Erbatur, Andrew M. Marshall and Christophe Ringeissen, "Knowledge Problems in Protocol Analysis: Extending the Notion of Subterm Convergent", Logical Methods in Computer Science 22(2), Article 15 (2026), doi:10.46298/lmcs-22(2:15)2026, arXiv:2401.17226v5, Section 4, proof of Lemma 4.1 (not read; unverified).
