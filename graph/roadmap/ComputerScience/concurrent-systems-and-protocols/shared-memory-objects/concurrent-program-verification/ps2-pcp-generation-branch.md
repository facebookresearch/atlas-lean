# Generation branch of the PS 2.0 PCP program

Let $((u_1,v_1),\ldots,(u_n,v_n))$ be a Post correspondence instance with $n\ge 1$ and all words nonempty over a finite alphabet $\Sigma$. Take distinct separator and end symbols $\#$ and $e$ outside $\Sigma\cup\{0,\ldots,n\}$, and set $D=\Sigma\cup\{0,\ldots,n\}\cup\{\#,e\}$. The names $x$, $\mathit{index}$, $\mathit{term}$ and $\mathit{validate}$ designate four distinct shared locations, each storing a value in $D$.

Define the generation branch as a finite directed instruction graph. Each read vertex names a shared location and has a successor specified for each returned value in $D$. Each write vertex names a shared location, a constant in $D$ to store there, and one successor. Each read and write carries the relaxed access tag $\mathsf{rlx}$. The exit vertex has no instruction or successor.

The entry vertex reads $\mathit{term}$. Its successor for $0$ is the first vertex of the following chain of writes, with one vertex per write: for $i=1,\ldots,n$ in increasing order, write $i$ to $\mathit{index}$, then write the letters of $u_i$ to $x$ in word order with a write of $\#$ to $x$ immediately after each letter, then write $\#$ to $\mathit{index}$. The last write of the chain leads back to the entry. For every nonzero result, the entry instead leads to a vertex that writes $e$ to $\mathit{index}$ and then leads to the exit. The guard selecting this block, a relaxed read of $\mathit{validate}$ that returns $0$, is outside the graph.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

None.

## Sources

- Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna and Viktor Vafeiadis, "The Decidability of Verification under PS 2.0", ESOP (2021), doi:10.1007/978-3-030-72019-3_1; arXiv:2007.09944v5, Section 3, Figure 5 and accompanying program description, pp. 1:10–1:11.
