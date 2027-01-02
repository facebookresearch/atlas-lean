# The modal word test on a finite linear state

Fix the alphabet and code of a finite linear state, let $H$ abbreviate $\heartsuit$, and write $\widehat K_x$ for the possibility modality of agent $x$. For a finite word $h$ over the alphabet, define two formulas $u_+(h)$ and $u_-(h)$ by recursion. For the empty word $\epsilon$, set $u_+(\epsilon)=H$ and $u_-(\epsilon)=\neg H$. For a letter $\ell$ and a tail word $v$, set

$$u_+(\ell v)=H\land\operatorname{enc}(\ell)\land\widehat K_a u_-(v),$$

$$u_-(\ell v)=\neg H\land\operatorname{enc}(\ell)\land\widehat K_b u_+(v).$$

Set $\operatorname{wenc}(h)=u_+(h)\lor u_-(h)$.

**Lemma.** Let $S_n(c)$ be a finite linear state with world set $I_n$, let $k\in I_n$, and let $h$ be any finite word of length $r\ge 0$ over the coding alphabet. Write its letters as $h_j$ for $0\le j<r$. Evaluated at world $k$, the formula $\operatorname{wenc}(h)$ holds if and only if $k+r\in I_n$ and $c(k+j)=h_j$ for every $0\le j<r$. For $r=0$ the letter condition is vacuous.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Finite linear epistemic states](finite-linear-epistemic-state.md)

## Proof depends on

The proof uses the possibility semantics and the equivalence classes in the linked definitions; no additional lemma is needed.

## Expansion

Induct on the word. For the empty word, one of the two parity formulas holds at every world. For a nonempty word, only the branch matching the parity of $k$ can hold, and the code test in that branch checks its first letter. At an even world the only opposite-parity $a$-neighbor is the next world to the right, if present; at an odd world the $b$-relation plays the same role. The other possibility, the world itself, has the wrong parity for the tail formula. Apply induction at the right neighbor to test the remaining letters. Even the empty-tail formula requires that last neighbor, so a word of length $r$ reads positions $k$ through $k+r-1$ and then tests parity at $k+r$.

## Sources

- Sébastien Lê Cong, Sophie Pinchinat, and François Schwarzentruber, “Small Undecidable Problems in Epistemic Planning,” *IJCAI 2018*, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §2, possibility semantics; §3.3, the recursion defining $\operatorname{wenc}$ immediately before Theorem 2.
