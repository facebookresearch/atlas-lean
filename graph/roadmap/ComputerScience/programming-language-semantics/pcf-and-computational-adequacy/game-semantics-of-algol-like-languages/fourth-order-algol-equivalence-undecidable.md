# Murawski: observational equivalence of fourth-order Idealized Algol is undecidable

Murawski proved that observational equivalence of finitary Idealized Algol with active expressions is undecidable already for closed terms of one fixed fourth-order type, by encoding queue machines into complete plays of the game model.

**Theorem (Murawski, 2005).** Fix $N > 0$. Finitary Idealized Algol with active expressions (IA) is the simply typed call-by-name λ-calculus over the base types $\mathsf{com}$, $\mathsf{exp} = \{0, \dots, N\}$ and $\mathsf{var}$, with the following typing rules (where $B$ ranges over $\{\mathsf{com}, \mathsf{exp}\}$):

- constants $i : \mathsf{exp}$ for $i \le N$, $\mathsf{skip} : \mathsf{com}$ and the divergent $\Omega : \mathsf{com}$;
- $\mathsf{case}(M)[M_0, \dots, M_N] : B$ for $M : \mathsf{exp}$ and $M_i : B$;
- variables, λ-abstraction and application;
- sequential composition $M ; N : B$ for $M : \mathsf{com}$ and $N : B$, so that expressions may perform side effects before returning a value (active expressions);
- dereferencing $!M : \mathsf{exp}$ and assignment $M := N : \mathsf{com}$ for $M : \mathsf{var}$ and $N : \mathsf{exp}$;
- block allocation $\mathsf{new}\, X\, \mathsf{in}\, M : B$;
- the variable constructor $\mathsf{mkvar}\, M\, N : \mathsf{var}$ for $M : \mathsf{exp} \to \mathsf{com}$ and $N : \mathsf{exp}$.

There is no recursion or iteration. Terms $\Gamma \vdash M_1, M_2 : T$ are observationally equivalent if, for every IA context $C$ such that $C[M_1]$ and $C[M_2]$ are closed of type $\mathsf{com}$, $C[M_1]$ terminates if and only if $C[M_2]$ terminates. Adding recursion to the contexts does not change this relation. Then observational equivalence of IA terms is undecidable. More precisely, there is no algorithm deciding, for closed terms $M$ of type

$$
(((\mathsf{com} \to \mathsf{com}) \to \mathsf{com}) \to \mathsf{com}) \to \mathsf{com},
$$

whether $M$ is observationally equivalent to $\lambda h. \Omega$. This type has order $4$, where $\mathrm{ord}(B) = 0$ for base types and $\mathrm{ord}(T_1 \to T_2) = \max(\mathrm{ord}(T_1) + 1, \mathrm{ord}(T_2))$.

## Expansion

The proof uses the fully abstract game model of IA. A play is complete if every question in it has been answered, and for a strategy $\sigma$, $\mathrm{comp}(\sigma)$ is the set of all nonempty complete plays of $\sigma$ (§3); the empty play belongs to every strategy, including that of $\lambda h.\Omega$, so it is excluded. By full abstraction (Theorem 3.6), observational approximation coincides with inclusion of these sets, and in particular a closed term $M$ of the displayed type satisfies $M \cong \lambda h.\Omega$ exactly when $\mathrm{comp}(\llbracket M \rrbracket) = \emptyset$.

The intermediate problem concerns Γ-machines (Definitions 7.1 and 7.4). A Γ-store holds entries $0, \dots, n$, each with a symbol and two flags ACCESSED and MARKED; initially it holds one dummy entry that is accessed and unmarked. ADD $c$ appends an unaccessed, unmarked entry with symbol $c$; GET nondeterministically chooses indices $j < i$ such that entry $i$ is unaccessed and entry $j$ is accessed and unmarked, sets entry $i$ accessed and entry $j$ marked, and returns the symbol of entry $i$, failing if no such pair exists. A Γ-machine is a finite-state control with ADD states, GET states and final states; it *halts* if some run reaches a final state, a failed GET leaving the machine stuck. A store used as a queue (each GET choosing the first unaccessed entry $i$ and $j = i - 1$) has its accessed entries forming an initial segment, and any deviation leaves an unaccessed entry between accessed ones that can never be accessed later; hence if every entry is accessed at the end, the store was used as a queue that is now empty (Example 7.3).

Successful runs and acceptance are therefore different predicates. Theorem 7.6 constructs, for each Γ-machine, a closed term $M_0$ of the displayed type (using local variables STATE, FIRST, ACCESS, MARKING, and per-block variables SYMBOL, ACCESSED, MARKED) such that $\mathrm{comp}(\llbracket M_0 \rrbracket)$ consists exactly of the positions representing *halting* runs of the unrestricted Γ-store, in which the store need not have behaved as a queue. Definition 7.7 defines *acceptance* of a word $x_1 \cdots x_k$: the machine halts from the store initialized with the dummy entry followed by unaccessed entries $x_1, \dots, x_k$, and every entry of the store has been accessed when it halts; with this condition Γ-machines behave exactly as finite machines with a queue, and every Turing machine has an equivalent Γ-machine (Theorem 7.8, storing the tape between delimiters in the queue), so it is undecidable whether a Γ-machine accepts the empty word.

Proposition 7.9 bridges the two: for every Γ-machine there is a closed finitary term $M$ of the displayed type such that the machine accepts the empty word if and only if $\mathrm{comp}(\llbracket M \rrbracket) \ne \emptyset$. The term $M$ modifies $M_0$ by replacing the subterm $f([\,!\mathrm{STATE} \in Q_{\mathrm{GET}}\,]; \mathit{get})$ with $(f([\,!\mathrm{STATE} \in Q_{\mathrm{GET}}\,]; \mathit{get})); [\,!\mathrm{ACCESSED} = +\,]$. Every complete play of a halting run ends with a series of answers that close the ADD blocks from right to left before the final moves; the added assertion is evaluated in each block as it is closed, so this final scan reaches a complete play only if every store entry has ACCESSED set, which is exactly the extra acceptance condition. Theorem 7.10 then combines Proposition 7.9 with Theorem 3.6: emptiness of $\mathrm{comp}(\llbracket M \rrbracket)$, equivalently $M \cong \lambda h.\Omega$, is undecidable for closed $M$ of the displayed type.

The same paper shows that second-order, third-order and higher-order IA terms represent exactly the regular, context-free and recursively enumerable languages. This places the undecidability boundary between the third-order fragment, where Ong's pushdown-automata method applies, and the fourth.

Key unstated prerequisites needed before this node is ready for formalization:

- Syntax (Figure 1), big-step semantics and observational approximation of finitary IA with active expressions and $\mathsf{mkvar}$.
- The full abstraction theorem for the game model of IA in terms of complete plays (the paper's Theorem 3.6).
- Γ-stores and Γ-machines (Definitions 7.1 and 7.4), the queue behaviour of fully accessed stores (Example 7.3), acceptance (Definition 7.7) and the equivalence with Turing machines (Theorem 7.8).
- The term of Theorem 7.6 whose nonempty complete plays are the halting runs, and its modification with the final ACCESSED scan in Proposition 7.9.

## Depends on

- [Simple types](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus/ty.md)

## Proof depends on

- [Abramsky–McCusker: full abstraction for Idealized Algol](full-abstraction-for-idealized-algol.md)

## Sources

- A. S. Murawski, "About the undecidability of program equivalence in finitary languages with state", *ACM Transactions on Computational Logic* 6(4) (2005), 701–726, [https://doi.org/10.1145/1094622.1094626](https://doi.org/10.1145/1094622.1094626). Numbering follows the author's revised version: §2 and Figure 1 (syntax and Definition 2.1), Theorem 3.6 (full abstraction), §3 for complete plays and $\mathrm{comp}$, Definitions 7.1 and 7.4, Example 7.3, Theorem 7.6, Definition 7.7 and Theorem 7.8 (Γ-machines and acceptance), Proposition 7.9 and Theorem 7.10 (undecidability), and Theorem 1.1 (language classes by order).
- A. S. Murawski, "On program equivalence in languages with ground-type references", *Proceedings of the 18th Annual IEEE Symposium on Logic in Computer Science* (2003), 108–117, [https://doi.org/10.1109/lics.2003.1210050](https://doi.org/10.1109/lics.2003.1210050) (conference version).
