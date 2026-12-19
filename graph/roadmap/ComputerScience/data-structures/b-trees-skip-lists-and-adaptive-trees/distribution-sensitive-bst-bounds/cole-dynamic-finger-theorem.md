# Cole's dynamic finger theorem for splay trees

For every initial splay tree on $n$ keys and every access sequence $X$ of length $m$ on those keys, the total cost of serving $X$ by standard bottom-up (Sleator–Tarjan) splaying, where an access costs its number of single rotations, or $1$ if it makes none, is $O(m + n + \mathrm{DF}(X))$, settling Sleator and Tarjan's dynamic finger conjecture.

## Proof sketch

The proof spans two papers. Cole, Mishra, Schmidt and Siegel first analyze splay sorting of sequences made of $\log n$ blocks of keys, and Cole then completes the argument with an intricate amortized analysis that charges $O(\log(d+2))$ amortized rotations to an access at key distance $d$ from the previous access, grouping accesses by the scale $\lceil \log_2 d \rceil$ of their distances.

## Depends on

- [Dynamic finger bound](dynamic-finger-bound.md)
- [Bottom Up Splay With Rotations](bottom-up-splay-with-rotations.md)

## Sources

- Richard Cole, "On the Dynamic Finger Conjecture for Splay Trees. Part II: The Proof", SIAM Journal on Computing 30(1) (2000).
- Richard Cole, Bud Mishra, Jeanette Schmidt, Alan Siegel, "On the Dynamic Finger Conjecture for Splay Trees. Part I: Splay Sorting log n-Block Sequences", SIAM Journal on Computing 30(1) (2000).
- Daniel D. Sleator, Robert E. Tarjan, "Self-Adjusting Binary Search Trees", Journal of the ACM 32(3) (1985): Section 2, pp. 655–656 (the splaying step) and p. 658 (the cost of a splay); Section 7, Conjecture 2, p. 684.
