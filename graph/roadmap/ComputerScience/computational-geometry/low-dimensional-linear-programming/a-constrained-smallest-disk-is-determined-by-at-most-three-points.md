# A constrained smallest disk is determined by at most three points

For finite sets $Q, R \subseteq \mathbb{R}^2$, let $D(Q, R)$ be the closed disk of smallest radius that contains $Q$ and has every point of $R$ on its boundary circle, when such a disk exists; it is then unique when $Q \cup R \ne \emptyset$.

**Support lemma.** Let $Q, R \subseteq \mathbb{R}^2$ be finite sets with $|R| \le 2$ and $Q \cup R \ne \emptyset$. If $D(Q, R)$ exists, then there is a set $Q' \subseteq Q$ with $|Q'| \le 3 - |R|$ and $Q' \cup R \ne \emptyset$ such that $D(Q', R)$ exists and $D(Q, R) = D(Q', R)$.

No general-position assumption is made: points of $Q$ may lie on a common circle and may coincide with points of $R$.

## Depends on

- [Is Minimum](is-minimum.md)
- [A point outside the current disk lies on the new boundary](a-point-outside-the-current-disk-lies-on-the-new-boundary.md)

## Sources

- E. Welzl, "Smallest enclosing disks (balls and ellipsoids)", in H. Maurer (ed.), *New Results and New Trends in Computer Science*, Lecture Notes in Computer Science 555, Springer, 1991, pp. 359–370, author's copy <https://people.inf.ethz.ch/emo/PublFiles/SmallEnclDisk_LNCS555_91.pdf>: Lemma 1 (iii) gives a support bound with prescribed boundary points for nonempty input; part (i) supplies uniqueness.
