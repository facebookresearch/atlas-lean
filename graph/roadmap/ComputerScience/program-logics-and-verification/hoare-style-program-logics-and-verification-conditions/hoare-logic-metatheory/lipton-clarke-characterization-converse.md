# Uniform decidability of partial correctness forces decidable halting over finite interpretations

If the partial-correctness assertions true in each interpretation can be decided uniformly from its first-order theory, then halting over finite interpretations is decidable; this is the necessity half of the characterization stated by Lipton and proved by Clarke, German and Halpern.

**Theorem (Lipton, 1977; Clarke, German and Halpern, 1983).** Fix a finite first-order signature $\tau$ with equality and a programming language $\mathcal L$ whose programs use finitely many variables from a countably infinite set $X$ of variables. Assume: (a) for every $\tau$-structure $I$ (an *interpretation*, with nonempty domain $D$), every program $S$ denotes a relation $[\![S]\!]_I \subseteq D^{X} \times D^{X}$ between initial and final states; (b) whether a program halts depends only on the values of the variables occurring in it: if $\sigma_1$ and $\sigma_2$ agree on the variables of $S$, then some $\sigma'$ satisfies $(\sigma_1, \sigma') \in [\![S]\!]_I$ if and only if some $\sigma'$ satisfies $(\sigma_2, \sigma') \in [\![S]\!]_I$; and (c) the semantics is invariant under isomorphisms: for every isomorphism $\alpha \colon I \to J$, $(\sigma, \sigma') \in [\![S]\!]_I$ if and only if $(\alpha \circ \sigma, \alpha \circ \sigma') \in [\![S]\!]_J$. A *partial-correctness assertion* $\{p\}\,S\,\{q\}$, with $p, q$ first-order $\tau$-formulas, is *true in $I$* if for all $(\sigma, \sigma') \in [\![S]\!]_I$ with $I, \sigma \models p$ we have $I, \sigma' \models q$. Say that the true assertions are *uniformly decidable in the theory* if there is one oracle algorithm that, for every finite $\tau$-structure $I$, given the first-order theory $\mathrm{Th}(I)$ as an oracle and any assertion, decides whether the assertion is true in $I$. The *halting problem for $\mathcal L$ over finite interpretations* asks, given a program $S$, a finite $\tau$-structure $I$ presented by its domain $\{a_1, \dots, a_k\}$ and the tables of its functions and relations, and an initial state $\sigma$ (finitely presented, as only the values on the variables of $S$ matter), whether $S$ *halts* from $\sigma$ in $I$, that is, whether some $\sigma'$ satisfies $(\sigma, \sigma') \in [\![S]\!]_I$. Then: if the true partial-correctness assertions are uniformly decidable in the theory, the halting problem for $\mathcal L$ over finite interpretations is decidable.

## Remarks

The source's claims beyond the statement above. According to the abstract of the source, Clarke, German and Halpern show two things. For many programming languages and for expressive interpretations, sound and relatively complete Hoare logics exist, both for partial-correctness assertions and for termination assertions. And, under mild assumptions on the programming language and on the interpretation $I$, the assertions true in $I$ can be decided uniformly from $\mathrm{Th}(I)$ if and only if halting over finite interpretations is decidable for the language. These assumptions and the converse direction (decidable halting over finite interpretations gives uniform decidability) are those of the source and are not stated on this page. Apt's survey (Section 7.8) records that Lipton first stated the characterization and that the details of his proof were not fully worked out.

## Expansion

Let $I$ be a finite interpretation with domain $\{a_1, \dots, a_k\}$, given by its tables, let $S$ be a program with variables $x_1, \dots, x_r$ and let $\sigma$ be an initial state with $\sigma(x_j) = a_{\iota(j)}$. Choose fresh variables $y_1, \dots, y_k$ not occurring in $S$, and let $\delta(y_1, \dots, y_k)$ be the *diagram formula* of $I$: the conjunction of $y_i \ne y_j$ for $i \ne j$, of $\forall z\, (z = y_1 \vee \dots \vee z = y_k)$, and of one formula for each entry of the tables of $I$. For every function symbol $f$ of arity $m$ and all indices $i_1, \dots, i_m$ this is the equation $f(y_{i_1}, \dots, y_{i_m}) = y_j$, where $f^I(a_{i_1}, \dots, a_{i_m}) = a_j$ (for a constant $c$, the equation $c = y_j$, where $c^I = a_j$). For every relation symbol $R$ of arity $m$ and all indices $i_1, \dots, i_m$ it is the atom $R(y_{i_1}, \dots, y_{i_m})$ if $(a_{i_1}, \dots, a_{i_m}) \in R^I$, and its negation otherwise. This is a finite conjunction, since $\tau$ and the domain are finite; equations between nested terms are left out, because a single function symbol of positive arity already gives infinitely many of them. Let

$$
\mathrm{pre} = \delta(y_1, \dots, y_k) \wedge \bigwedge_{j=1}^{r} x_j = y_{\iota(j)} .
$$

A state $\rho$ satisfies $\mathrm{pre}$ in $I$ exactly when $\rho(y_i) = \alpha(a_i)$ for an automorphism $\alpha$ of $I$ and $\rho(x_j) = \alpha(\sigma(x_j))$ for all $j$. If $S$ halts from $\sigma$, the state that agrees with $\sigma$ on the $x_j$ and maps each $y_i$ to $a_i$ satisfies $\mathrm{pre}$ (with $\alpha$ the identity), and $S$ halts from it by (b), so $\{\mathrm{pre}\}\, S\, \{\mathrm{false}\}$ is false in $I$. If $S$ does not halt from $\sigma$, then by (c), applied to the automorphism $\alpha$, it does not halt from $\alpha \circ \sigma$, and by (b) it does not halt from any $\rho$ satisfying $\mathrm{pre}$, which agrees with $\alpha \circ \sigma$ on the $x_j$; so the assertion is true in $I$. Hence $\{\mathrm{pre}\}\, S\, \{\mathrm{false}\}$ is true in $I$ if and only if $S$ does not halt from $\sigma$. The theory $\mathrm{Th}(I)$ of a finite structure is decidable uniformly from its tables (a sentence is evaluated by finite search), so the oracle can be simulated, and the assumed uniform decision procedure, applied to $\{\mathrm{pre}\}\, S\, \{\mathrm{false}\}$, decides non-halting, hence halting, over finite interpretations. The construction of the formula $\mathrm{pre}$ from $(S, I, \sigma)$ is computable because $\tau$ is finite.

Key unstated prerequisites needed before this node is ready for formalization:

- The diagram formula of a finite structure and the characterization of its satisfying assignments as the images of the designated assignment under automorphisms.
- Invariance of the relational semantics under isomorphisms, and the dependence of halting only on the values of the variables occurring in a program.
- Decidability of the first-order theory of a finite structure, uniformly in its finite presentation.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. M. Clarke, S. M. German and J. Y. Halpern, "Effective axiomatizations of Hoare logics", Journal of the ACM 30(3) (1983), 612–636, [doi:10.1145/2402.322394](https://doi.org/10.1145/2402.322394) (the characterization, as stated in the authors' published abstract, summarized under Remarks).
- R. J. Lipton, "A necessary and sufficient condition for the existence of Hoare logics", in *Proceedings of the 18th Annual Symposium on Foundations of Computer Science* (1977), 1–6, [doi:10.1109/SFCS.1977.1](https://doi.org/10.1109/SFCS.1977.1) (the original statement of the characterization).
- K. R. Apt, "Ten Years of Hoare's Logic: A Survey—Part I", ACM Transactions on Programming Languages and Systems 3(4) (1981), 431–483, [doi:10.1145/357146.357150](https://doi.org/10.1145/357146.357150) (Section 7.8: Lipton's theorem and the remark that its details were not fully worked out).
