# The four-domain machine for a Post correspondence instance

Let $U=(U_1,\ldots,U_n)$ and $W=(W_1,\ldots,W_n)$ be the two rows of a list of $n\ge 1$ dominoes over a finite alphabet $\Sigma$ with at least two letters. Individual words may be empty in this definition. The state-observed machine $M(U,W)$ of Eggert, van der Meyden, Schnoor and Wilke uses four domains $A,B,C,D$. The only policy edges apart from the loops are

$$
A\rightarrowtail C,\quad A\rightarrowtail D,\quad B\rightarrowtail C,\quad C\rightarrowtail D.
$$

Each letter $a\in\Sigma$ gives one action of $A$. Domain $B$ has a switch action $w$ and one guess $g_j$ for each index $1\le j\le n$. Domain $C$ has just $\mathrm{end}$, and $D$ has no actions. Take all these action symbols to be distinct.

A state $(p,V,i,x)$ consists of a mode $p\in\{U,U',W\}$, a fragment $V$ (any prefix of any of the given words, including $\epsilon$, or the error symbol $\top$), an index $0\le i\le n$ and a bit $x$. The initial state is $(U,\epsilon,0,0)$. Treat the modes as distinct labels even for identical lists. Write $G(U)=G(U')=U$, $G(W)=W$, and let $F$ change $U$ to $U'$ while fixing $U'$ and $W$.

States with $x=1$ are absorbing. For $x=0$, the switch $w$ sets $p$ to $W$ if $p=U$ and otherwise leaves $p$ unchanged. It preserves $V,i,x$. Each other action replaces $p$ by $F(p)$ and makes the following updates, evaluated in the old state. Unmentioned coordinates stay unchanged.

- A letter $a$ replaces $V$ by $Va$ if $V\ne\top$ and $Va$ is a prefix of some word in $G(p)$, and by $\top$ otherwise.
- A guess $g_j$ sets $i$ to $j$. It resets $V$ to $\epsilon$ if $V=G(p)_j$ and sets it to $\top$ otherwise.
- The action $\mathrm{end}$ sets $x$ to $1$. It keeps $V=\epsilon$ and sends every other fragment to $\top$.

Use distinct observation symbols $\bot,\top,0,\ldots,n,U,W$. Both $A$ and $B$ always observe $\bot$. Domain $C$ observes $i$ for $V=\epsilon$, $\top$ for $V=\top$ and $\bot$ otherwise. Domain $D$ observes $\bot$ while $x=0$. Once $x=1$, it observes $G(p)$ if $V=\epsilon$ and $i\ne0$, and $\top$ in every other case.

## Depends on

- [Domino (Post correspondence problem)](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)
- [TO-security for intransitive information flow policies](to-security-for-intransitive-policies.md)

## Proof depends on

None.

## Sources

- S. Eggert, R. van der Meyden, H. Schnoor and T. Wilke, [*The Complexity of Intransitive Noninterference*](https://cgi.cse.unsw.edu.au/~meyden/research/complexity-ini.pdf), IEEE Symposium on Security and Privacy, 2011, authors' copy, §IV.D, proof of Theorem 5, PDF pp. 11–13 (definition of $M(U,W)$). The nonempty list ensures that the initial empty fragment is a prefix. The separate labels make the notation explicit.
- The same authors, [*Complexity and Unwinding for Intransitive Noninterference*](https://arxiv.org/pdf/1308.1204v1), arXiv:1308.1204v1, 2013, §5.5, proof of Theorem 4, pp. 31–33 (same construction).
