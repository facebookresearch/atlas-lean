# Rolling a die over a fully labeled rectangular board

A *standard die* is a unit cube whose faces are labeled $1, \dots, 6$ with opposite labels summing to $7$; there are two standard dice, mirror images of each other, and one of them is fixed throughout. The die sits on the integer grid of the plane, covering one unit cell $[i, i+1] \times [j, j+1]$ with $i, j \in \mathbb{Z}$. Its *orientation* is which face points in each of the six directions up, down, $\pm x$ and $\pm y$; there are $24$ orientations. A *state* is a pair of a cell and an orientation, so it records both the occupied square and the orientation of the die. A *roll* tips the die over one of the four edges of its bottom face onto the cell that shares that edge: when it rolls in a direction $d$, the face that pointed opposite to $d$ comes to the top, the top face comes to point in direction $d$, the face that pointed in direction $d$ goes to the bottom, the bottom face comes to point opposite to $d$, and the two faces whose outward normals are horizontal and perpendicular to $d$ keep their directions. The die is never rotated within a cell.

A *fully labeled rectangular board* is the set $R = \{0, \dots, m-1\} \times \{0, \dots, n-1\}$ of cells, $m, n \ge 1$, with the cell $(0, 0)$ at the origin, together with a label $\lambda(c) \in \{1, \dots, 6\}$ for every cell $c \in R$; there are no free or blocked cells, and the die never leaves $R$. A *solution* is a sequence of states $(c_0, o_0), (c_1, o_1), \dots, (c_{mn-1}, o_{mn-1})$ such that $c_0 = (0, 0)$, each state after the first arises from the previous one by a roll, the cells $c_0, \dots, c_{mn-1}$ are pairwise distinct, so that every cell of $R$ is visited exactly once, and for every $k$ the face on top in orientation $o_k$ has label $\lambda(c_k)$. The initial orientation $o_0$ may be any orientation with $\lambda(0, 0)$ on top.

## Depends on

- [Graph with a Hamiltonian path](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-path.md)

## Sources

- [The Open Problems Project, problem 68](https://topp.openproblem.net/p68), source file `Problems/P.000068` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement (the starting position of the die, the board and the rolling rule) and Partial and Related Results (no free cells in the posed problem).
- K. Buchin, M. Buchin, E. D. Demaine, M. L. Demaine, D. El-Khechen, S. P. Fekete, C. Knauer, A. Schulz and P. Taslakian, "On rolling cube puzzles", *Proceedings of the 19th Canadian Conference on Computational Geometry* (CCCG 2007), 141–144, <https://cccg.ca/proceedings/2007/05b5.pdf>: §1 (standard dice and the rolling rule) and §2 (states).
