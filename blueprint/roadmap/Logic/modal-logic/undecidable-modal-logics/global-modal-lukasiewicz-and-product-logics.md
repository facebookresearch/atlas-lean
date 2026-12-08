# Global modal Łukasiewicz and product logics are not recursively enumerable

Global consequence in Kripke models valued in the standard Łukasiewicz algebra, or in the standard product algebra, is not recursively enumerable: no recursive axiomatization of these modal many-valued logics exists.

Modal formulas are built from a countably infinite set $\mathrm{Var}$ of propositional variables and the constants $0, 1$ by $\wedge, \vee, \cdot, \to$ and unary $\square, \lozenge$. For an algebra $A$ on $[0,1]$, an *$A$-Kripke model* $\langle W, R, e \rangle$ is a Kripke frame with a valuation $e : W \times \mathrm{Var} \to A$, extended to formulas by the operations of $A$ and by $e(v, \square\varphi) = \inf_{Rvw} e(w, \varphi)$ and $e(v, \lozenge\varphi) = \sup_{Rvw} e(w, \varphi)$ (on $[0,1]$ these always exist, so every model is safe). For a finite set $\Gamma$ and a formula $\varphi$, $\Gamma$ *globally entails* $\varphi$ over a class of models if in every model of the class where each formula of $\Gamma$ takes value $1$ at every world, $\varphi$ also takes value $1$ at every world.

**Theorem (Vidal).** Let $\vdash_{K\mathrm{Ł}}$ and $\vdash_{K\Pi}$ be the global consequence relations over all Kripke models valued in the standard MV-algebra $[0,1]_{\mathrm{Ł}}$ ($a \cdot b = \max\{0, a + b - 1\}$, $a \to b = \min\{1, 1 - a + b\}$) and in the standard product algebra $[0,1]_\Pi$ ($a \cdot b = ab$, $a \to b = 1$ if $a \le b$ and $b/a$ otherwise), respectively. The sets $\{(\Gamma, \varphi) \mid \Gamma \vdash_{K\mathrm{Ł}} \varphi\}$ and $\{(\Gamma, \varphi) \mid \Gamma \vdash_{K\Pi} \varphi\}$, with $\Gamma$ finite, are not recursively enumerable; hence neither logic is recursively axiomatizable (Theorem 4.8 and Corollary 4.10 of the source). The same holds for global consequence over finite models only, $\vdash_{\omega K\mathrm{Ł}}$ and $\vdash_{\omega K\Pi}$ (Corollary 4.4 of the source).

Whether these consequence relations are $\Pi^0_2$-complete, like the tautologies of first-order Łukasiewicz and product logics, is left open in the source.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Kripke model](../kripke-semantics/kripke-model.md)

## Proof depends on

- [Global modal many-valued logics are undecidable](global-modal-many-valued-logics.md)

## Expansion

*Finite models.* If the propositional consequence of the algebras is decidable, as for Łukasiewicz and product logic, then non-consequence over finite models is recursively enumerable: enumerate finite models and check each (Lemma 4.3). Were $\vdash_{\omega K\mathrm{Ł}}$ also recursively enumerable, it would be decidable, contradicting the undecidability theorem; so it is not (Corollary 4.4).

*All models.* Using the witnessed-model completeness of first-order Łukasiewicz logic (Hájek), a recursive translation adds to $\Gamma$ and $\varphi$ formulas $\Xi(p)$, $\xi(p, q)$, $\psi(p, q)$ in two fresh variables that force the relevant worlds to have finite height, so that $\Gamma \vdash_{\omega K\mathrm{Ł}} \varphi$ iff $\Gamma, \Xi(p), \xi(p, q) \vdash_{K\mathrm{Ł}} \varphi \vee \psi(p, q)$ (Lemma 4.7). An enumeration of $\vdash_{K\mathrm{Ł}}$ would therefore enumerate $\vdash_{\omega K\mathrm{Ł}}$ (Theorem 4.8). For product logic, the isomorphism between $[0,1]_{\mathrm{Ł}}$ and the restriction of $[0,1]_\Pi$ to an interval $[a, 1]$ gives a recursive reduction of $\vdash_{K\mathrm{Ł}}$ to $\vdash_{K\Pi}$ (Lemma 4.9, Corollary 4.10).

## Sources

- A. Vidal, "Undecidability and non-axiomatizability of modal many-valued logics", *The Journal of Symbolic Logic* 87(4):1576–1605, 2022, <https://doi.org/10.1017/jsl.2022.32>; numbers from arXiv:2101.08767v2, <https://arxiv.org/abs/2101.08767v2>: Section 4: Lemma 4.3, Corollary 4.4, Lemma 4.7, Theorem 4.8, Lemma 4.9 and Corollary 4.10.
