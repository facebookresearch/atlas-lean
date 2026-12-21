# Small-step semantics of Yang and O’Hearn’s RAM language

Let variables range over a countably infinite set. A store $s$ assigns an integer to each variable, and a heap $h$ is a finite partial map from $\mathbb N=\{0,1,\ldots\}$ to $\mathbb Z$. Write $f[i\mapsto v]$ for the map obtained by setting $i$ to $v$ and leaving all other entries unchanged. Arithmetic expressions are built from variables, $0$, $1$, addition, multiplication and subtraction. Boolean expressions are built from false, implication, and equality and strict order on arithmetic expressions. Both kinds of expression have their usual values $[\![A]\!]_s$ in the store alone. Commands are the finite terms formed by the constructors below.

The configurations are running triples $(C,s,h)$, terminal pairs $(s,h)$, and a distinct fault configuration $\mathrm{fault}$. The one-step relation $\leadsto$ is the least relation closed under these rules:

- Assignment $x:=E$ returns $(s[x\mapsto[\![E]\!]_s],h)$.
- For lookup $x:=[E]$, mutation $[E]:=F$, and disposal $\mathrm{dispose}(E)$, let $a=[\![E]\!]_s$. If $a\notin\operatorname{dom}(h)$, the command steps to $\mathrm{fault}$. Otherwise lookup returns $(s[x\mapsto h(a)],h)$, mutation returns $(s,h[a\mapsto[\![F]\!]_s])$, and disposal returns $(s,h)$ with the heap entry at $a$ removed.
- For $x:=\mathrm{cons}(E_1,\ldots,E_n)$ with $n\ge 1$, every $m\in\mathbb N$ such that $\{m+i-1:1\le i\le n\}\cap\operatorname{dom}(h)=\varnothing$ gives a step. Its result is $(s[x\mapsto m],h\cup u)$, where $u$ has exactly the entries $u(m+i-1)=[\![E_i]\!]_s$ for $1\le i\le n$, and the union is the union of partial maps with disjoint domains.
- In $C_1;C_2$, a step of $C_1$ to a running triple $(D,t,k)$ gives $(D;C_2,t,k)$, a step to a terminal pair $(t,k)$ gives $(C_2,t,k)$, and a fault step gives $\mathrm{fault}$.
- A conditional $\mathbf{if}\ B\ \mathbf{then}\ C_1\ \mathbf{else}\ C_2$ steps to the selected branch in the unchanged store and heap, choosing $C_1$ when $B$ evaluates to true and $C_2$ otherwise.
- A loop $W=\mathbf{while}\ B\ \mathbf{do}\ C$ steps to $(C;W,s,h)$ when $B$ evaluates to true and to $(s,h)$ otherwise.

Terminal pairs and the fault configuration have no outgoing steps.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Yang and P. O’Hearn, “A Semantic Basis for Local Reasoning,” Foundations of Software Science and Computation Structures (FoSSaCS 2002), LNCS 2303, doi:10.1007/3-540-45931-6_28, Section 2, Tables 1–2.
