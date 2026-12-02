# A partially retroactive priority queue in logarithmic time

Although one retroactive change to a priority queue's history can change the lifetime of every element, there is a partially retroactive priority queue with $O(\log m)$-time retroactive updates and $O(1)$-time queries about the present.

The priority queue supports $\mathrm{insert}(k)$, $\mathrm{delete\text{-}min}()$ and the query $\mathrm{find\text{-}min}()$; keys are distinct and only valid histories are allowed (no $\mathrm{delete\text{-}min}()$ on an empty queue). Write $Q_t$ for the set of keys present at time $t$ and $Q_{\mathrm{now}}$ for the present set; for a key $k$ let $t_k$ be its insertion time and $d_k$ its deletion time. Let $I_{\ge t} = \{k : t_k \ge t\}$, $I_{\le t} = \{k : t_k \le t\}$ and $D_{\ge t} = \{k \notin Q_{\mathrm{now}} : d_k \ge t\}$. There is a *bridge* at time $t$ if $Q_t \subseteq Q_{\mathrm{now}}$.

- After $\mathrm{Insert}(t, \text{“}\mathrm{insert}(k)\text{”})$, exactly one key enters $Q_{\mathrm{now}}$, namely $\max\bigl(k, \max D_{\ge t}\bigr)$ (just $k$ when $D_{\ge t}$ is empty). After $\mathrm{Delete}(t)$ of a $\mathrm{delete\text{-}min}()$, the key entering $Q_{\mathrm{now}}$ is $\max D_{\ge t}$.
- If $t'$ is the last bridge before $t$, then $\max D_{\ge t} = \max\,(I_{\ge t'} \setminus Q_{\mathrm{now}})$.
- After $\mathrm{Insert}(t, \text{“}\mathrm{delete\text{-}min}()\text{”})$, the key leaving $Q_{\mathrm{now}}$ is $\min Q_{t'}$, where $t'$ is the first bridge after $t$; after $\mathrm{Delete}(t)$ of an $\mathrm{insert}(k)$, it is $k$ if $k \in Q_{\mathrm{now}}$ and $\min Q_{t'}$ otherwise. At a bridge $t'$, $Q_{t'} = I_{\le t'} \cap Q_{\mathrm{now}}$.

**Theorem.** There is a partially retroactive priority queue supporting retroactive updates in $O(\log m)$ time and present-time queries in $O(1)$ time.

The structure keeps the update history in a linked list and $Q_{\mathrm{now}}$ in a balanced search tree. Giving weight $0$ to $\mathrm{insert}(k)$ with $k \in Q_{\mathrm{now}}$, $+1$ to $\mathrm{insert}(k)$ with $k \notin Q_{\mathrm{now}}$ and $-1$ to $\mathrm{delete\text{-}min}()$, the bridges are exactly the prefixes of the history with weight sum $0$, which a balanced tree over the history with prefix sums and subtree extrema of keys finds in $O(\log m)$ time, together with the maximum of $I_{\ge t'} \setminus Q_{\mathrm{now}}$ or the minimum of $I_{\le t'} \cap Q_{\mathrm{now}}$.

## Depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)

## Proof depends on

- [Partially and fully retroactive data structures](partially-and-fully-retroactive-data-structures.md)

## Expansion

- Lemma 6 (key entering Q_now after a retroactive insert) via the step-function argument in the L-shaped representation.
- Lemma 7 (max D_{>=t} equals the max of I_{>=t'} minus Q_now for the last bridge t' before t).
- Lemma 8 and Corollaries 1-2 (key leaving or entering Q_now after the other three kinds of retroactive change).
- Balanced-tree augmentation over the history supporting prefix-sum search for bridges and range extrema of keys in O(log m).

## Sources

- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007](https://doi.org/10.1145/1240233.1240236): Section 5.4: the definitions of $Q_t$, $I_{\ge t}$, $D_{\ge t}$ and bridges, Lemma 6, Corollary 1, Lemma 7, Lemma 8, Corollary 2 and Theorem 9 with its proof (weights $0, +1, -1$, bridges as zero prefix sums)
- [E. D. Demaine, J. Iacono and S. Langerman, "Retroactive data structures", *ACM Transactions on Algorithms* 3(2), Article 13, 2007, authors' copy — readable copy](https://erikdemaine.org/papers/Retroactive_TALG/paper.pdf)
