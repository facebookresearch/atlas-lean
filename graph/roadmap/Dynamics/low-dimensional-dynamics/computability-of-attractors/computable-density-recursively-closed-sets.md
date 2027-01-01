# Nonempty recursively closed sets have uniformly computable dense sequences

Let $(X,d)$ be a complete separable metric space with a fixed dense sequence $(s_i)_{i\ge0}$. Suppose one algorithm, given integers $i,j,n\ge0$, approximates $d(s_i,s_j)$ to within $2^{-n}$. An ideal ball is an open ball $B(s_i,r)$ with $i\ge0$ and positive rational radius $r$. Let $C\subset X$ be nonempty and closed, and suppose an algorithm enumerates exactly the pairs $(i,r)$ for which $B(s_i,r)\cap C\ne\varnothing$. Then there is a sequence $(x_k)_{k\ge0}$ in $C$ that is dense in $C$ and uniformly computable: a single algorithm, given integers $k,n\ge0$, returns an index $j$ with $d(s_j,x_k)<2^{-n}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Galatolo, M. Hoyrup and C. Rojas, "Dynamics and abstract computability: computing invariant measures", Discrete and Continuous Dynamical Systems 29 (2011), no. 1, 193–212, doi:10.3934/dcds.2011.29.193; arXiv:0903.2385v2, Definition 2.8.1 and Proposition 2.8.1, p. 12.
