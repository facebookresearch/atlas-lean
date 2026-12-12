# Space bound for work-stealing schedules of fully strict computations

Any $P$-processor schedule of a fully strict multithreaded computation that maintains the busy-leaves property uses at most $P \cdot S_1$ stack space, where $S_1$ is the space required by a standard depth-first sequential execution.

Let $\mathcal{C}$ be a fully strict multithreaded computation in which each thread $\Gamma$ allocates an activation frame of nonnegative size $s(\Gamma) \ge 0$ when spawned and frees it upon termination (only after all its children have terminated). Let $S_1$ denote the stack depth of $\mathcal{C}$, i.e., the maximum total activation-frame space simultaneously allocated along any single root-to-leaf path of the spawn tree (the minimum space of a sequential execution).

**Theorem (Blumofe–Leiserson Space Bound — Lemma 2 and Theorem 5).** For every $P \ge 1$, every $P$-processor execution schedule of $\mathcal{C}$ satisfying the [busy-leaves property](busy-leaves-property-of-work-stealing.md)—and in particular every execution of the Blumofe–Leiserson randomized work-stealing algorithm—has peak activation-frame space $S_P$ satisfying

$$
S_P \le P \cdot S_1.
$$

## Proof sketch

At any step $t$, let $L_t$ be the set of extant leaf threads in the activation tree. By the [busy-leaves property](busy-leaves-property-of-work-stealing.md), every extant leaf in $L_t$ is currently assigned to a distinct processor, so $|L_t| \le P$. Every extant thread in the activation tree is an ancestor of at least one leaf in $L_t$, because the tree is finite and every maximal downward path from an extant thread ends at an extant leaf. Summing the frame sizes along the root-to-leaf path for each $\ell \in L_t$ covers every extant thread at least once (since frame sizes are nonnegative), and each root-to-leaf path has total frame size at most $S_1$. Therefore

$$
\sum_{\Gamma \text{ extant at } t} s(\Gamma) \le \sum_{\ell \in L_t} \sum_{\Gamma \text{ ancestor of } \ell} s(\Gamma) \le |L_t| \cdot S_1 \le P \cdot S_1.
$$

## Depends on

- [Busy-leaves property of randomized work stealing](busy-leaves-property-of-work-stealing.md)
- [Time bound for randomized work stealing](time-bound-for-randomized-work-stealing.md)

## Proof depends on

- [Busy-leaves property of randomized work stealing](busy-leaves-property-of-work-stealing.md)

## Sources

- R. D. Blumofe and C. E. Leiserson, "Scheduling Multithreaded Computations by Work Stealing", *Journal of the ACM* 46(5):720–748, 1999, [doi:10.1145/324133.324234](https://doi.org/10.1145/324133.324234), Section 3 (Lemma 2 and Theorem 3) and Section 4 (Theorem 5).
