# Clustering with spectral norm and the k-means algorithm

Kumar and Kannan showed that if every data point is closer to its own cluster center than to any other by a margin governed by the spectral norm of the data minus centers matrix, then spectral projection followed by Lloyd's k-means iterations recovers the clustering.

**Theorem (Kumar–Kannan, 2010).** Let $A \in \mathbb{R}^{n \times d}$ have rows $A_1, \ldots, A_n$ partitioned into $k$ clusters $T_1, \ldots, T_k$ with centers $\mu_r = \frac{1}{|T_r|}\sum_{i \in T_r}A_i$, and let $C$ be the matrix whose $i$-th row is the center of $A_i$'s cluster. Say that $A_i \in T_r$ satisfies the proximity condition if, for every $s \ne r$, the projection of $A_i$ onto the line through $\mu_r$ and $\mu_s$ is closer to $\mu_r$ than to $\mu_s$ by at least

$$
\Delta_{rs} = c\,k\left(\frac{1}{\sqrt{|T_r|}} + \frac{1}{\sqrt{|T_s|}}\right)\|A - C\|_2
$$

for a sufficiently large absolute constant $c$. If all points satisfy the proximity condition, then the algorithm that projects the rows of $A$ onto the span of the top $k$ right singular vectors, computes an approximately optimal $k$-means clustering of the projected points, and then runs Lloyd's iterations on the original points, converges to the correct clustering $T_1, \ldots, T_k$. If all but an $\varepsilon$ fraction of the points satisfy the condition, the clustering misclassifies at most $O(k^2\varepsilon n)$ points. These conditions are satisfied with high probability by mixtures of well-separated Gaussians and by planted partition models.

## Expansion

Projecting onto the best rank-$k$ subspace moves each cluster center by an amount controlled by $\|A - C\|_2/\sqrt{|T_r|}$, and an approximately optimal $k$-means clustering of the projected points has centers close to the true centers by a Cauchy–Schwarz argument on the Frobenius norm of the rank-$k$ projection of $A - C$. The proximity condition then ensures that each Lloyd step reduces the distance of every estimated center to its true center geometrically, because the points closer to the wrong estimated center form a set whose total mass is bounded by the spectral norm of $A - C$; at convergence every point is assigned to its own cluster.

Key unstated prerequisites needed before this node is ready for formalization:

- Best rank-$k$ approximations and the spectral norm of the data-minus-centers matrix.
- Constant-factor approximations of $k$-means and their center accuracy after projection.
- Convergence of Lloyd's iterations under the proximity condition.

## Depends on

- [The cost never increases along a run of Lloyd's algorithm](../k-means-clustering/antitone.md)

## Proof depends on

- [The cost never increases along a run of Lloyd's algorithm](../k-means-clustering/antitone.md)

## Sources

- A. Kumar and R. Kannan, "Clustering with spectral norm and the k-means algorithm", Proceedings of the 51st IEEE Symposium on Foundations of Computer Science (FOCS 2010), 299–308, [doi:10.1109/FOCS.2010.35](https://doi.org/10.1109/FOCS.2010.35) (main theorem under the proximity condition).
