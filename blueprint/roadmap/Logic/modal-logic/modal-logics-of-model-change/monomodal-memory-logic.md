# Monomodal memory logic

The language $\mathcal{ML}(\mathsf r,\mathsf k)$ extends basic modal logic with a unary
*remember* operator $\mathsf r$ and a nullary *known* test $\mathsf k$. With a countably
infinite supply of propositional letters, the primitive formulas have grammar

$$
\varphi ::= p \mid \mathsf k \mid \neg\varphi \mid \varphi\wedge\psi
            \mid \Diamond\varphi \mid \mathsf r\varphi.
$$

The other Boolean connectives and $\Box$ are abbreviations. A model is a single-relation
Kripke model $(W,R,V)$ together with a memory $S\subseteq W$. The clauses for letters,
negation, conjunction and $\Diamond$ are the ordinary modal ones with the memory unchanged.
The new clauses at $w\in W$ are

$$
\begin{aligned}
(W,R,V,S),w\models\mathsf r\varphi &\quad\Longleftrightarrow\quad
 (W,R,V,S\cup\{w\}),w\models\varphi,\\
(W,R,V,S),w\models\mathsf k &\quad\Longleftrightarrow\quad w\in S.
\end{aligned}
$$

A formula is satisfiable if it holds at some world of some such model **with initially empty
memory**. Remembering a world does not move the evaluation to another world.

## Depends on

- [Kripke model](../kripke-semantics/kripke-model.md)
- [Satisfaction in a Kripke model](../kripke-semantics/satisfies.md)
- [Semantics of possibility](../kripke-semantics/satisfies-dia.md)

## Proof depends on

None.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §3, Definitions 4–5 and the definition of satisfiability, pp. 4–5.
