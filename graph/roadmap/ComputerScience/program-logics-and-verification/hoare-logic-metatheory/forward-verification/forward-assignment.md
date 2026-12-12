# Forward assignment with an old-value witness

Fix a first-order arithmetic language with equality and a structure for it with domain $D$; a store assigns a value in $D$ to every variable. Let $e$ be a term and $P$ a formula of this language. Here `x := e` denotes the relation pairing each store $s$ with $s[x\mapsto v]$, where $v$ is the value of $e$ in $s$: only $x$ changes. This is assignment in regular programs over first-order terms, not an IMP command, whose arithmetic expressions form a separate syntax. For a variable $z$ distinct from $x$ and occurring in neither $P$ nor $e$, a store $t$ belongs to $\mathrm{SP}_{x:=e}(P)$ exactly when

$$
t\models\exists z.\ P[z/x]\land x=e[z/x].
$$

In both the formula and the term, $[z/x]$ renames the free variable $x$ to $z$, avoiding capture. The free $x$ in the equality is the final value; the quantified $z$ ranges over $D$ and stands for the old value. The display says that a set of stores and a formula agree at every store; it is not an identity of formulas, and the quantifier cannot always be eliminated.

Over the integers, from $x=4$ the assignment `x := 3` gives $\exists z.\ z=4\land x=3$, true exactly when $x=3$, and `x := x + 1` gives $\exists z.\ z=4\land x=z+1$, true exactly when $x=5$; from $0\le x\le 3$, `x := x + 1` gives $1\le x\le 4$. Substituting $x+1$ for $x$ in $x=4$ would give $x=3$ instead, and keeping $x=4$ while adding $x=3$ would give no store at all. Freshness is needed too: if $P$ is $z=0$, the formula $\exists z.\ z=0\land x=1$ says only $x=1$, while every final store of `x := 1` from $P$ also has $z=0$.

## Expansion

Statement prerequisites:

- [Final-state strongest postcondition](final-image.md)
- [Renaming free variables of a formula](../../../../Logic/first-order-logic/first-order-syntax/rename.md)
- [Renaming free variables of a term](../../../../Logic/first-order-logic/first-order-syntax/rename-term.md)

Proof prerequisites:

- [Truth of a renamed formula](../../../../Logic/first-order-logic/first-order-syntax/realize-rename.md): for a final store $t$ and witness $a$, the truth of $P[z/x]$ at $t[z\mapsto a]$ is the truth of $P$ under the valuation obtained by composing that store with the renaming.
- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md): since $z$ is fresh for $P$, the composed valuation agrees on the free variables of $P$ with the store $t[x\mapsto a]$.

The same renaming preserves the value of the term: evaluating $e[z/x]$ in $t[z\mapsto a]$ gives the value of $e$ in $t[x\mapsto a]$. For an occurrence of $x$ both readings give $a$; other variables of $e$ keep their values. Function applications preserve the equality of their argument values, giving the claim by induction on $e$.

Two facts about updating one variable connect the old and new stores. Each holds at every variable, so the stores are equal as functions: if $t=s[x\mapsto v]$ then $s=t[x\mapsto s(x)]$, and $t[x\mapsto a][x\mapsto t(x)]=t$ for every $a$.

Given an execution from $s$ to $t=s[x\mapsto v]$, where $v$ is the value of $e$ in $s$, take $a=s(x)$. Then $t[x\mapsto a]=s$, so the first conjunct holds because $P(s)$ does, and the second because $t(x)=v$. Conversely, given a witness $a$, put $s=t[x\mapsto a]$. The first conjunct gives $P(s)$, and the second gives $t(x)=v$ for the value $v$ of $e$ in $s$. Then $s[x\mapsto v]=t[x\mapsto a][x\mapsto t(x)]=t$, so $(s,t)$ belongs to the relation of `x := e`.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Assignment”, the rule and its three worked examples, pp. L11.7–L11.8; §6, the proof of both directions of the assignment law, which uses the store equation $\nu[x\mapsto a][x\mapsto \nu[x\mapsto a]\llbracket e(x)\rrbracket]=\nu$, pp. L11.8–L11.9.
