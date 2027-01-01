# Finite linear epistemic states

**Definition.** Let $\Sigma$ be a finite alphabet with a distinguished blank $\square$, and fix an injection $B:\Sigma\to\{0,1\}^5$ with $B(\square)=(0,0,0,0,0)$. For $\ell\in\Sigma$, let $\operatorname{enc}(\ell)$ be the conjunction that requires $p_i$ to have truth value $B(\ell)_i$ for each $1\le i\le 5$: the conjunct is $p_i$ for bit $1$ and $\neg p_i$ for bit $0$.

Let $n\ge 1$ be odd and let $c:\mathbb Z\to\Sigma$ satisfy $c(k)=\square$ whenever $|k|\ge n-1$. The finite linear state $S_n(c)$, relative to $B$, is the pointed S5 state with agents $a,b$, propositions $p_1,\ldots,p_5,\heartsuit$, worlds $I_n=[-n,n]\cap\mathbb Z$, and actual world $0$. The relation for agent $a$ has a two-element equivalence class $\{k,k+1\}$ for every even $k\in I_n$ with $k+1\in I_n$. The relation for agent $b$ has a two-element equivalence class $\{k-1,k\}$ for every even $k\in I_n$ with $k-1\in I_n$. In each relation the unpaired endpoint is a singleton class. At world $k$, the propositions $p_1,\ldots,p_5$ encode $c(k)$ via $B$, and $\heartsuit$ is true exactly when $k$ is even.

In particular, the terminal and preterminal worlds on both sides encode the blank. The case $n=1$ is allowed; its three worlds all encode blanks.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)

## Sources

- Sébastien Lê Cong, Sophie Pinchinat, and François Schwarzentruber, “Small Undecidable Problems in Epistemic Planning,” *IJCAI 2018*, pp. 4780–4786, <https://ijcai.org/proceedings/2018/0664.pdf>, §2, Definition 1; §3.2, finite linear states, conditions 1–4 (pp. 4782–4783).
