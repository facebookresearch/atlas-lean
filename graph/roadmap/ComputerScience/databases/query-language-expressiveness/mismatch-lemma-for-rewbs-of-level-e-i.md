# Mismatch lemma for regular expressions with binding of level E_i

Fix a countably infinite set $D$ of data values. Let the alphabet contain letters $a_1, b_1, a_2, b_2, \dots$, all distinct, and let $d[j_1, j_2] \in D$, for $j_1, j_2 \ge 1$, be pairwise distinct. For $n \ge 1$ define data words $u_{i,n}$ by induction on $i \ge 1$:

$$
u_{1,n} = \prod_{j=1}^{n^2} (a_1, d[1, j])\,(b_1, d[1, j]), \qquad u_{i,n} = \prod_{j=1}^{n^2} (a_i, d[i, j])\; u_{i-1,n}\; (b_i, d[i, j]) \quad (i \ge 2),
$$

the products being concatenations in increasing order of $j$. Let $\mathrm{Mismatch}_{i,n}$ be the set of data words obtained from $u_{i,n}$ by changing data values, so that the letters stay the same, in which there are positions $p \lt p'$ and an index $j \le i$ such that $p$ carries $(a_j, d)$, $p'$ carries $(b_j, d')$ with $d \ne d'$, and no position strictly between $p$ and $p'$ carries the letter $b_j$.

**Theorem.** Let $i \ge 1$ and let $e$ be an expression of level $E_i$, in the sense of [regular expressions with binding and nesting levels](regular-expressions-with-binding-and-levels.md), in which no two bindings use the same variable. There is a number $N$ such that for every $n \gt N$, every valuation $\nu$ defined on the free variables of $e$ and all data words $x$ and $z$: if $x\, u_{i,n}\, z \in L(e, \nu)$, with $L(e, \nu)$ as in [the language of a regular expression with binding](language-of-a-regular-expression-with-binding.md), then $x\, u'\, z \in L(e, \nu)$ for some $u' \in \mathrm{Mismatch}_{i,n}$.

## Depends on

- [Regular expressions with binding and nesting levels](regular-expressions-with-binding-and-levels.md)
- [Language of a regular expression with binding](language-of-a-regular-expression-with-binding.md)

## Proof depends on

None.

## Sources

- M. Praveen and B. Srivathsan, *Nesting depth of operators in graph database queries: expressiveness vs. evaluation complexity*, in *43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016)*, Leibniz International Proceedings in Informatics 55, pp. 117:1–117:14, 2016, doi:10.4230/LIPIcs.ICALP.2016.117: data values from a countably infinite set (§2, p. 117:3); the automata of expressions (§3, p. 117:5); the words $u_{i,n}$, the set $\mathrm{Mismatch}_{i,n}$, and Lemma 3.2 with its proof idea (§3, pp. 117:5–117:6). Conventions: the source takes for $N$ the largest of the numbers $|A(e')| + 1$ and $|\mathrm{var}(e')| + 1$ over the subexpressions $e'$ of $e$, where $A(e')$ is the automaton that it associates with an expression, whose transitions are labelled by expressions of lower levels or by bindings, $|A(e')|$ is its number of states and $\mathrm{var}(e')$ the set of variables of $e'$ (Lemma 3.2, p. 117:6, and §3, p. 117:5). <https://doi.org/10.4230/LIPIcs.ICALP.2016.117>
