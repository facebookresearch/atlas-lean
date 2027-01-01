# First-meeting times in Peter's four-deme stepping-stone chain

**Lemma (Peter, ‘Stepping-stone models,’ Equation 35 and the two paragraphs following it).** Let $0<M\le 1/4$ be the migration parameter in a discrete-time pair chain on four demes numbered $1,2,3,4$ along a line. The same-deme state $A$ is absorbing. Under exchange of the two lineages and reflection $i\mapsto 5-i$, the different-deme classes are represented by $(1,2)$, $(1,3)$, $(1,4)$, and $(2,3)$. In the order $A,(1,2),(1,3),(1,4),(2,3)$, the one-step transition matrix, with the starting state indexing the row, is

$$P=\begin{pmatrix}
1&0&0&0&0\\
2M&1-3M&M&0&0\\
0&M&1-3M&M&M\\
0&0&2M&1-2M&0\\
2M&0&2M&0&1-4M
\end{pmatrix}.$$

Let $Q$ be the lower-right $4\times4$ block of $P$, $I$ the $4\times4$ identity matrix, and $\mathbf{1}$ the column of four ones. Let $v$ be the column of expected numbers of steps to first same-deme contact, in the order $(1,2),(1,3),(1,4),(2,3)$. These expectations are finite, $I-Q$ is invertible, and

$$v=(I-Q)^{-1}\mathbf{1}.$$

To see this from the transition matrix $P$, note that the probabilities of reaching $A$ in at most three steps are bounded below by $2M$, $2M^2$, $4M^3$, and $2M$ in the four respective starting classes. For $(1,3)$ use the path through $(1,2)$; for $(1,4)$ use the path through $(1,3)$ and then $(1,2)$. Each bound is at least $4M^3>0$. Iterating the bound in blocks of three steps gives a geometric upper bound on the probability of not yet reaching $A$, so the mean hitting times are finite. The row sums of $Q^3$ are the probabilities of remaining outside $A$ after three steps and are at most $1-4M^3$. Thus $Q^3$ strictly reduces the maximum absolute entry of any nonzero vector it acts on. A vector fixed by $Q$ would also be fixed by $Q^3$, so only the zero vector is fixed by $Q$. Hence $I-Q$ is invertible.

Conditioning on the first step now gives $v=\mathbf{1}+Qv$, whose unique solution is the displayed formula. The step into $A$ counts as one step, with no further waiting included. The [general killed-pair model](../../../coalescent-theory/structured-coalescent/strobeck-nagylaki-invariance-size-weighted-mean.md) instead stops at coalescence, not at first contact.

## Sources

- B. M. Peter, “Admixture, Population Structure, and F-Statistics,” *Genetics* 202(4) (2016), 1485–1501, <https://doi.org/10.1534/genetics.115.183913>. “Population structure models,” subsection “Stepping-stone models,” Equation 35 and the two paragraphs following it (the absorbing rule and the first-meeting vector, respectively); [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC4905545/).
