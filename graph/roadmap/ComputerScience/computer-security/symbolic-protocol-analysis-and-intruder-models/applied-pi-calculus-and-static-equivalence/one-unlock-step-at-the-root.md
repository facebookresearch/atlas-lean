# A recipe for the block-and-unlock target has exactly one unlock step at the root

Let $R$ be the [block-and-unlock system](block-and-unlock-rewrite-system.md) for $n\ge1$ pairs of nonempty words over $\{a,b\}$. Let $\alpha_0,\beta_0$ be binary words, let $c,d,e$ be distinct free constants, and for distinct variables $x,y,z$ let

$$
\sigma=\{x\mapsto\widetilde\alpha_0(c),\ y\mapsto\widetilde\beta_0(c),\ z\mapsto\mathit{locked}(\mathit{unlocked}(e))\}.
$$

Let $\zeta$ be a term that contains neither $c$ nor $e$ and has its variables among $x,y,z$, and let $\zeta\sigma\to_R^*f(c,d,c,\mathit{unlocked}(e))$ by a given sequence of rewrite steps. Then $\zeta=f(\zeta_1,\zeta_2,\zeta_3,\zeta_4)$ for some terms $\zeta_i$, and every term of the sequence has the root symbol $f$. Exactly one step of the sequence applies the unlock rule at the root, and no step before it applies a block rule at the root.

So $\zeta_1\sigma\to_R^*u$ and $\zeta_3\sigma\to_R^*u$ for the common first and third argument $u$ at this step.

## Depends on

- [The block-and-unlock rewrite system for binary word pairs](block-and-unlock-rewrite-system.md)
- [Term rewriting systems](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md)

## Proof depends on

- [Block-and-unlock steps keep the root symbol and the outer word of a term](rewriting-keeps-the-outer-word.md)

## Expansion

Compare the statement with the proof of the cited lemma.

## Sources

- Carter Bunch, Saraid Dwyer Satterfield, Serdar Erbatur, Andrew M. Marshall and Christophe Ringeissen, "Knowledge Problems in Protocol Analysis: Extending the Notion of Subterm Convergent", Logical Methods in Computer Science 22(2), Article 15 (2026), doi:10.46298/lmcs-22(2:15)2026, arXiv:2401.17226v5, Section 4, proof of Lemma 4.1 (not read; unverified), for the system, the frame and the target.

The statement in this form and its proof are derived here.
