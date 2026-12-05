# Record Of

For lengths `L j` indexed from zero (label $j+2$), `recordOf L i` is the pair
$(R_{i+1},A_{i+1})$. Find the least maximizer on the whole sequence, then repeatedly
on the suffix strictly after the previous choice; if a maximum is not attained, choose
the first index of that suffix instead. For the $(i+1)$st selected index $p$, the pair is

$$
\left(1+\#\{j\lt p:L(j)>L(p)\},\ p+2\right).
$$

Only strictly longer earlier entries contribute, not ties. When the suffix maximum is
attained, no later length is larger, so this prefix count plus one is the global rank.

## Sources

- Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3), §3, record labels and global ranks in (3.2).
