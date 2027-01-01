# Unmarked reachable word pairs are the completed PCP concatenations

**Lemma.** Let $P=((s_i,t_i))_{i=1}^n$ be any list of $n\ge1$ pairs of finite binary words. Use the marked append configuration $(\sigma_P,C_P)$ and the encoding $h(0)=00$, $h(1)=01$ extended by concatenation. A configuration is reachable here if there is a finite execution from $(\sigma_P,C_P)$, including an execution of length zero. Call its stored pair $(str_1@A,str_2@A)$ unmarked if $str_1@A$ is empty or begins with $0$. The set of reachable unmarked pairs is exactly

$$
\bigl\{\bigl(h(s_{i_1}\cdots s_{i_m}),h(t_{i_1}\cdots t_{i_m})\bigr):m\ge0,\ i_j\in\{1,\ldots,n\}\text{ for }1\le j\le m\bigr\}.
$$

The two concatenations for $m=0$ are empty. In every reachable configuration, whether marked or unmarked, $str_2@A$ is empty or begins with $0$.

**Proof.** Initially both words are empty. Only the appending component writes either result or either temporary copy, and it cannot start a new round before finishing the current one. Session initiation and the two copies leave the results unchanged. Every writer of $r@B$ sends one of the distinct tags $c_i=1^i$, so the nested conditional selects an index in $\{1,\ldots,n\}$. By the conditional transition rules, testing the guard and taking the first communication of the chosen branch happen in a single transition. The continuation then contains the two remaining communications of that branch, so later writes to $r@B$ cannot change the index used by the round.

The first return puts a leading $1$ on the new first word. That marker persists through the second return, which updates the second word. The third return removes the marker by sending the new first word without its leading $1$. The two results are then the previous results extended by $h(s_i)$ and $h(t_i)$, respectively. The second word is always a concatenation of encoded words. Every nonempty such concatenation begins with $0$, as does every nonempty unmarked first word. Induction on the completed rounds gives the stated form for every reachable unmarked pair, including states reached after copying but before the next first return.

Conversely, to realize any prescribed finite sequence of indices, run the append component through the copies in each round. Schedule the writer of the desired index to open a session and send its tag, then run the append component through all three returns without another writer step. Parallel interleaving permits this schedule for each round. The initial state realizes the empty sequence.

## Depends on

- [The marked append choreography for binary Post correspondence](pcp-choreography-with-a-marker.md)

## Proof depends on

- [The global calculus of choreographies](global-calculus.md)

## Sources

- Marco Carbone, Davide Grohmann, Thomas T. Hildebrandt, and Hugo A. López, "A Logic for Choreographies," *Electronic Proceedings in Theoretical Computer Science* 69 (2011), pp. 29–43, <https://doi.org/10.4204/EPTCS.69.3>; [arXiv version 1](https://arxiv.org/pdf/1110.4159v1), Table 1 (p. 32), Remark 2.3 (p. 33), and Definition 4.2 (pp. 37–38). The invariant is proved here for the marked variant, not asserted for the source's two-return encoding.
