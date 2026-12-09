# Short Yao–Yao paths for six-cone Theta edges

Fix a finite set $P$ of distinct planar points and an integer $m\ge6$. Use a common positive horizontal starting ray and sectors that include their clockwise boundary and exclude their counterclockwise boundary. For each directed edge $a\to b$ of the six-cone Theta graph on $P$, there is an undirected path from $a$ to $b$ in $YY_{6m}(P)$ of Euclidean length at most $5.832\|a-b\|$.

## Depends on

- In the six-cone Theta graph, the outgoing choice in a nonempty sector minimizes the distance from the apex to the candidate's orthogonal projection on the cone bisector. Break projection ties by the Euclidean distance from the apex to the candidate and any remaining ties arbitrarily.
- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md). The $6m$-cone grid refines the six-cone grid, with $m$ fine sectors per Theta sector. Both Yao passes use Euclidean distance and choose one minimum when tied.

## Proof depends on

- The six-cone Theta stretch bound of $2$ used in Bauer and Damian's Theorem 1, including its use for a closest Theta edge in the induction base case.
- Bauer and Damian's Lemmas 3–6 bound the lengths of the Theta detours around the surviving Yao edge and ensure their individual Theta edges are strictly shorter than the original $ab$.
- The four geometric cases in their proof of Theorem 7 bound the concatenated replacement by the stated factor for $m\ge6$.

For the edge $a\to b$, let $a\to b'$ be the first-pass Yao edge in the fine sector at $a$ containing $b$, and let $a'\to b'$ be the edge left by the incoming pruning in the sector at $b'$ containing $a$. Then $\|a'-b'\|\le\|a-b'\|\le\|a-b\|$. In the general case the proof finds Theta detours from $a$ to $a'$ and from $b'$ to $b$ using individual edges shorter than $ab$. Induction replaces those edges by Yao–Yao paths. Joining these two paths to the retained edge $a'b'$ gives the required route; when a choice was already the desired edge, the corresponding detour is unnecessary. Bounding the retained edge alone would not control the whole path, and the proof does not require $ab$ to survive pruning.

## Expansion

Separate the short Theta detours of Lemmas 3–6 from the final length computation. Keep the original edge and the two passes' choices distinct. In particular, the induction needs a bound on each edge of a detour, not just on its total length.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196; [author version](https://arxiv.org/abs/1206.3628v1), §1–1.1, Theorem 1, Lemmas 3–6, and §3, Theorem 7 and equation (3).
