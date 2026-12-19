# Quaternary matrices for infinite correspondence

Take nine ordered pairs $(u_i,v_i)$, $1\le i\le 9$, of **nonempty** finite words on $\{0,2\}$. For a finite or infinite sequence $w$ of indices in $\{1,\ldots,9\}$, let $u(w)$ and $v(w)$ concatenate the respective words in that order. An infinite solution is an infinite $w$ with $u(w)=v(w)$.

For a digit word $a=a_1\cdots a_m$ put $[a]=\sum_{j=1}^m a_j4^{1-j}$, with $[\varepsilon]=0$ for the empty word. The associated instance has initial column $x=(0,1,1)^T$, target $y=(0,0,0)^T$ and rational matrices

$$
M_i=\begin{pmatrix}
1 &[u_i]& -[v_i] \\
0 &4^{-|u_i|}& 0 \\
0 &0&4^{-|v_i|}
\end{pmatrix},
$$

where $|a|$ denotes word length. For a finite index word $w=w_1\cdots w_k$, put $M_w=M_{w_k}\cdots M_{w_1}$, with $M_\varepsilon$ the identity.

## Depends on

- [The infinite Post correspondence problem](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md)
- [Instance](../instance.md)

## Proof depends on

None.

## Sources

- Nathanaël Fijalkow, Engel Lefaucheux, Pierre Ohlmann, Joël Ouaknine, Amaury Pouly and James Worrell, *On the Monniaux Problem in Abstract Interpretation*, authors’ [arXiv:1907.08257v1](https://arxiv.org/pdf/1907.08257v1) (2019), §3, pp. 6–7 (instances), and §4.1, pp. 10–11 (word pairs, encoding and matrices). The [arXiv listing](https://arxiv.org/abs/1907.08257v1) links the [SAS 2019 proceedings chapter](https://doi.org/10.1007/978-3-030-32304-2_9), *Static Analysis*, LNCS 11822, pp. 162–180 (not read; unverified).
