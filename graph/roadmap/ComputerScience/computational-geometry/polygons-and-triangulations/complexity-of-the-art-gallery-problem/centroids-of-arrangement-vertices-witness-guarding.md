# Centroids of arrangement vertices witness guarding

**Lemma (Abrahamsen, Adamaszek and Miltzow, in the proof of Theorem 4).** Let $P$ be a polygon in the sense of [the art gallery problem](the-art-gallery-problem.md); let $G$ be a finite set of points of the plane. Let $L$ be the set of lines that contain an edge of $P$ or contain a point $g \in G$ together with a corner of $P$ other than $g$, and write $X$ for the set of points where two non-parallel lines of $L$ cross. A point $p$ sees a point $q$ when $P$ contains the closed segment joining them. Then every point of $P$ is seen by some point of $G$ exactly when every point of $P$ of the form $(a + b + c)/3$, with $a, b, c \in X$, is seen by some point of $G$.

## Depends on

- [The art gallery problem](the-art-gallery-problem.md)

## Proof depends on

None.

## Expansion

A good expansion adds a page for the faces of the [arrangement](../../arrangements-and-duality/arrangement-of-lines.md) of $L$: each face is open and convex and lies either in $P$ or outside $P$; $P$ is the union of the closures of the faces contained in it; each face contained in $P$ is the interior of a convex polygon with at least three corners, all in $X$, and the centroid of any three distinct corners of that polygon lies in the face; and each point of $G$ sees either every point of the closure of a face or no point of the face.

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: §2, pp. 9–10, the witness set of centroids of three intersection points. <https://arxiv.org/abs/1704.06969v4>
