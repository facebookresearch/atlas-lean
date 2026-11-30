# Torsion submodule

Let $R$ be a commutative ring with identity and $M$ an $R$-module. An element $x \in M$ is a *torsion element* if $ax = 0$ for some $a \in R$ that is not a zero divisor. The torsion elements form a submodule $M_{\mathrm{tors}}$ of $M$, the *torsion submodule*. When $R$ is an integral domain the condition says that $ax = 0$ for some $a \ne 0$, that is, that the annihilator of $x$ is nonzero. A module is *torsion* if $M_{\mathrm{tors}} = M$ and *torsion-free* if $M_{\mathrm{tors}} = 0$; over an integral domain the quotient $M/M_{\mathrm{tors}}$ is torsion-free. Mathlib defines the torsion submodule for modules over commutative semirings, with non-zero-divisors defined as for rings. Over $\mathbb{Z}$ the torsion submodule of an abelian group is its subgroup of elements of finite order.

## Sources

- Paul Garrett, *Abstract Algebra*, course notes 2023–24, chapter 11 Finitely-generated modules, https://www-users.cse.umn.edu/~garrett/m/algebra/notes_2023-24/11.pdf, Proposition 2.0.3 (section 11.2).
- Keith Conrad, *Introductory notes on modules*, expository notes, https://kconrad.math.uconn.edu/blurbs/linmultialg/moduleintro.pdf, Section 4.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the torsion submodule of the elements annihilated by some non-zero-divisor: [Submodule.torsion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Torsion/Basic.lean#L200 "Submodule.torsion").
