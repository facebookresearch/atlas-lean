# List replicability of a learning rule

Let $X$ be a measurable space and $H\subseteq\{0,1\}^X$. For a probability measure $D$ on $X\times\{0,1\}$ write $e_D(h)=D\{(x,y):h(x)\ne y\}$ for the error of a binary hypothesis $h$ and $e_D^*=\inf_{h\in H}e_D(h)$, with $\inf\varnothing=+\infty$. Call $D$ realizable if $e_D^*=0$.

Fix $\varepsilon\in[0,+\infty]$, a nonnegative integer $L$ and a family of deterministic learning rules $(A_n)_{n\ge0}$, each taking $n$ labelled examples to a binary hypothesis on $X$. The family is **$(\varepsilon,L)$-list replicable** if for each $\delta\in(0,+\infty]$ there is a nonnegative integer $n$ such that for each realizable $D$ one can choose $L$ binary hypotheses $h_1,\ldots,h_L$ on $X$ with

$$
e_D(h_i)\le\varepsilon\quad(1\le i\le L),\qquad
D^n\{S:A_n(S)\in\{h_1,\ldots,h_L\}\}\ge\max(1-\delta,0).
$$

The list may repeat hypotheses and need not lie in $H$. For $L=0$ the list and the event are empty. The lower bound is zero for $\delta\ge1$, including $+\infty$. The sample has product law $D^n$, with the empty sample for $n=0$. Measures of arbitrary sets mean outer measures. On a countable $X$ with measurable singletons all these sets are measurable. Without realizable distributions the requirement on the list is vacuous.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `IsListReplicable`: the family indexed by sample size, extended parameters and indexed list.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.3, Definition 4, p. 5 (not read; unverified): the countable-domain version with labels $\pm1$. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).
- P. Dixon, A. Pavan, J. Vander Woude and N. V. Vinodchandran, [*List and Certificate Complexities in Replicable Learning*](https://proceedings.neurips.cc/paper_files/paper/2023/file/61d0a96d4a73b626367310b3ad32579d-Paper-Conference.pdf), NeurIPS 2023, Definition 3.1 and §6 (not read; unverified), and [arXiv:2304.02240v1](https://arxiv.org/pdf/2304.02240v1) (2023), §5.1, Definition 5.4 (not read; unverified): related formulations with lists of size at most $k$ and explicit accuracy and confidence inputs. The latter uses labels from a target in the concept class.
