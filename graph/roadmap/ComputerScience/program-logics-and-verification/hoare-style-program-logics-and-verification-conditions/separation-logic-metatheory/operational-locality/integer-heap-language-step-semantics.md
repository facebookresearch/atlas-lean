# Small-step semantics of the integer heap language

Let $V$ be the set of variable names. A store is a total map $s:V\to\mathbb Z$, and a heap is a finite partial map $h:\mathbb N\rightharpoonup\mathbb Z$, with $0\in\mathbb N$. Integer expressions are built from variables, $0$, $1$, addition, multiplication, and subtraction. Boolean expressions are built from false, implication, equality of integer expressions, and strict inequality of integer expressions. Write $E(s)$ and $B(s)$ for their usual evaluations in the store; neither evaluation reads the heap. For a map $f$, write $f[a\mapsto v]$ for the map that takes value $v$ at $a$ and agrees with $f$ elsewhere.

Commands are the finite terms formed by the command constructors below, where $x\in V$, $E,F,E_i$ are integer expressions, $B$ is a Boolean expression, and $D,D_1,D_2$ are commands. The configurations of the transition system are running triples $(C,s,h)$, normal terminal pairs $(s,h)$, and a distinct configuration $\mathrm{fault}$. The one-step relation $\to$ is the least relation given by the following rules:

- **Assignment:** $x:=E$ steps to $(s[x\mapsto E(s)],h)$ from store $s$ and heap $h$.
- **Read:** For $x:=[E]$, put $a=E(s)$. If $a\in\operatorname{dom}(h)$, the successor is $(s[x\mapsto h(a)],h)$; otherwise it is $\mathrm{fault}$.
- **Write:** For $[E]:=F$, put $a=E(s)$. If $a\in\operatorname{dom}(h)$, the successor is $(s,h[a\mapsto F(s)])$; otherwise it is $\mathrm{fault}$.
- **Disposal:** For $\operatorname{dispose}(E)$, put $a=E(s)$. If $a\in\operatorname{dom}(h)$, the successor is $(s,h|_{\operatorname{dom}(h)\setminus\{a\}})$; otherwise it is $\mathrm{fault}$.
- **Allocation:** For $x:=\operatorname{cons}(E_1,\ldots,E_n)$ with $n\ge 1$, every $m\in\mathbb N$ such that $m+i-1\notin\operatorname{dom}(h)$ for all $1\le i\le n$ gives a successor $(s[x\mapsto m],h\cup k)$, where $k$ has exactly the entries $k(m+i-1)=E_i(s)$ for $1\le i\le n$. The union is of maps with disjoint domains; there is no preference among eligible addresses.
- **Sequencing:** For $(D_1;D_2,s,h)$, a step of $(D_1,s,h)$ to $(D_1',s',h')$ gives successor $(D_1';D_2,s',h')$. A step to $(s',h')$ gives successor $(D_2,s',h')$. A step to $\mathrm{fault}$ gives successor $\mathrm{fault}$.
- **Conditional:** From $(\operatorname{if}\ B\ \operatorname{then}\ D_1\ \operatorname{else}\ D_2,s,h)$, the successor is $(D_1,s,h)$ if $B(s)$ is true and $(D_2,s,h)$ otherwise.
- **Loop:** For $W=\operatorname{while}\ B\ \operatorname{do}\ D$, the successor of $(W,s,h)$ is $(D;W,s,h)$ if $B(s)$ is true and $(s,h)$ otherwise.

Normal terminal pairs and $\mathrm{fault}$ have no outgoing steps.

## Depends on

- [Transition systems for operational semantics](../../../../programming-language-semantics/the-imp-language/operational-semantics-of-imp/transition-systems-for-operational-semantics.md)

## Proof depends on

None.

## Sources

- H. Yang and P. O’Hearn, “A Semantic Basis for Local Reasoning,” Foundations of Software Science and Computation Structures (FoSSaCS 2002), LNCS 2303, Springer, 2002, pp. 402–416, doi:10.1007/3-540-45931-6_28, Section 2, Tables 1 and 2.
