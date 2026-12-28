# Equal decoded projections detect Post correspondence solutions

Let $n\ge 1$ and let $\alpha_i,\beta_i$ be finite words over a finite alphabet $\Gamma$ for $1\le i\le n$. Use the process-tagged pair encodings $E_1,E_2$. Let $L$ consist of the unwrapped words

$$
E_1(\alpha_{i_1})E_2(\beta_{i_1})\cdots E_1(\alpha_{i_k})E_2(\beta_{i_k})
$$

for $k\ge 1$ and $1\le i_j\le n$ for $1\le j\le k$, with repetition allowed. For $p\in\{1,2\}$, let $\pi_p(w)$ be the subsequence of events of $w$ owned by $p$, in their original order. Then there exist $w\in L$ and a finite word $u$ over $\Gamma$ such that $\pi_1(w)=E_1(u)$ and $\pi_2(w)=E_2(u)$ if and only if some nonempty index sequence in the stated range satisfies $\alpha_{i_1}\cdots\alpha_{i_k}=\beta_{i_1}\cdots\beta_{i_k}$. The word $w$ may be empty even though the index sequence is nonempty.

## Depends on

- [Encoding letters by process-tagged operation pairs](qsc-letter-pair-encoding.md)

## Proof depends on

None.

## Sources

- Brijesh Dongol and Robert M. Hierons, "Decidability and complexity for quiescent consistency and its variations", Information and Computation 257 (2017), 1–21, doi:10.1016/j.ic.2017.09.012; arXiv:1511.08447v1, Section 8.1, Lemma 13 and its preceding construction, p. 21.
